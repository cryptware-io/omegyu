/* oxlint-disable no-underscore-dangle -- Emscripten prefixes exported C symbols. */
// A single worker owns the compiler and its last elaborated file. The page
// serializes requests, including queries about that file's info tree.
let runtime, cache, compile, response;
let diagnostics = [];
let completed = [];
let failure = '';
const progress = (message) => postMessage({ message });

function line(text) {
  if (text.startsWith('[WASM DEBUG]') || text.startsWith('[DEBUG')) return;
  try {
    const item = JSON.parse(text);
    if (item.kind === 'goalsAccomplished' && item.pos && item.endPos)
      completed.push({ pos: item.pos, endPos: item.endPos });
    else if (!item.isSilent && item.severity && typeof item.data === 'string')
      diagnostics.push(item);
    else if ('goals' in item || 'items' in item || 'detail' in item) response = item;
  } catch {
    if (text.trim()) failure = text;
  }
}

async function verified(path, buffer) {
  const digest = new Uint8Array(await crypto.subtle.digest('SHA-256', buffer));
  const name = Array.from(digest.slice(0, 12), (b) => b.toString(16).padStart(2, '0')).join('');
  return path.endsWith('/' + name + '.bin');
}

// Count compressed bytes once, whether they came from the network,
// Cache Storage, or the copy already retained in this tab.
async function createMeter(manifest, loaded) {
  // Cache keys predict the download total, never the validity of a hit.
  // Reconcile the estimate when entries are evicted, damaged or added.
  const keys = await cache?.keys().catch(() => []);
  const present = new Set(keys?.map((request) => request.url));
  const missing = new Set(
    Object.keys(manifest.sizes).filter(
      (path) => !loaded.has(path) && !present.has(new URL(path, self.location).href),
    ),
  );
  let downloadBytes = [...missing].reduce((n, path) => n + manifest.sizes[path], 0);
  let phase = 'compiler';
  let received = 0;
  let cached = 0;
  let last = -Infinity;
  function publish() {
    last = performance.now();
    postMessage({ setup: { phase, received, cached, downloadBytes } });
  }
  publish();
  return {
    source(path, fromNetwork) {
      if (missing.has(path) === fromNetwork) return;
      if (fromNetwork) missing.add(path);
      else missing.delete(path);
      downloadBytes += manifest.sizes[path] * (fromNetwork ? 1 : -1);
      publish();
    },
    stage(next) {
      phase = next;
      publish();
    },
    add(amount, reused) {
      if (reused) cached += amount;
      else received += amount;
      if (performance.now() - last >= 80) publish();
    },
    size(path) {
      return manifest.sizes[path];
    },
  };
}

async function receive(path, meter) {
  // Let page navigation, editor code, and hover data take priority.
  const result = await fetch(path, { priority: 'low' });
  if (!result.ok || !result.body)
    throw new Error('Failed to load a Lean asset. Check your connection and try again.');
  const reader = result.body.getReader();
  const data = new Uint8Array(meter.size(path));
  let offset = 0;
  for (;;) {
    const { done, value } = await reader.read();
    if (done) break;
    if (offset + value.length > data.length) {
      await reader.cancel();
      throw new Error('Unexpected Lean asset size.');
    }
    data.set(value, offset);
    offset += value.length;
    meter.add(value.length, false);
  }
  if (offset !== data.length || !(await verified(path, data.buffer)))
    throw new Error('Lean asset checksum mismatch.');
  return data.buffer;
}

async function decode(path, meter, unpack) {
  let data = await cache
    ?.match(path)
    .then((r) => r?.arrayBuffer())
    .catch(() => undefined);
  if (data && data.byteLength === meter.size(path) && (await verified(path, data))) {
    meter.source(path, false);
    meter.add(data.byteLength, true);
    return unpack(data);
  }
  meter.source(path, true);
  data = await receive(path, meter);
  // Overlap the cache write with decoding. Keep one write per lane in
  // flight. A quota failure leaves the verified input available to Lean.
  const store = cache?.put(path, new Response(data)).catch(() => {});
  const [bytes] = await Promise.all([unpack(data), store]);
  return bytes;
}

// A Blob can be cloned across isolated tabs without duplicating its contents.
// The gzip trailer gives the exact decoded size for these sub-4-GiB chunks.
async function decompress(data, shareable = false) {
  const size = new DataView(data).getUint32(data.byteLength - 4, true);
  const stream = new Response(data).body.pipeThrough(new DecompressionStream('gzip'));
  if (shareable) {
    const blob = await new Response(stream).blob();
    if (blob.size !== size) throw new Error('Unexpected decompressed size.');
    return blob;
  }
  // Blob storage can be exhausted while a previous page is unloading.
  // A local decoder and its tab can use the same buffer without that quota.
  const bytes = new Uint8Array(new SharedArrayBuffer(size));
  const reader = stream.getReader();
  let offset = 0;
  for (;;) {
    const { done, value } = await reader.read();
    if (done) break;
    bytes.set(value, offset);
    offset += value.length;
  }
  if (offset !== size) throw new Error('Unexpected decompressed size.');
  return bytes;
}

// Shared decoders have no compiler, draft or diagnostics. Check the content
// address at this boundary too. A port cannot publish bytes under another key.
const archives = new Map();
const pending = new Map();
async function share(path, input) {
  if (archives.has(path)) return archives.get(path);
  if (!pending.has(path)) {
    const decodeInput = async () => {
      if (!(await verified(path, input))) throw new Error('Invalid Lean asset.');
      const blob = await decompress(input, true);
      archives.set(path, blob);
      return blob;
    };
    pending.set(
      path,
      decodeInput().finally(() => pending.delete(path)),
    );
  }
  return pending.get(path);
}
self.addEventListener('connect', ({ ports: [connection] }) => {
  connection.addEventListener('message', async ({ data, ports: [reply] }) => {
    if (!reply) return;
    try {
      if (data.kind === 'list') {
        reply.postMessage(archives, []);
        return;
      }
      const { path, input } = data;
      if (data.kind !== 'unpack' || typeof path !== 'string' || !(input instanceof ArrayBuffer))
        throw new Error('Invalid Lean asset.');
      reply.postMessage(await share(path, input), []);
    } catch {
      reply.postMessage(null, []);
    }
  });
  connection.start();
});

// No tab depends on another tab staying alive. A missing reply or a blocked
// worker falls back to the same verified input in the compiler worker.
function exchange(target, request, timeout) {
  return new Promise((resolve) => {
    const { port1, port2 } = new MessageChannel();
    const timer = setTimeout(() => finish(null), timeout);
    function onError(event) {
      event.preventDefault();
      finish(null);
    }
    target.addEventListener('error', onError);
    function finish(value) {
      target.removeEventListener('error', onError);
      clearTimeout(timer);
      port1.close();
      resolve(value);
    }
    port1.addEventListener('message', (event) => finish(event.data));
    port1.addEventListener('messageerror', () => finish(null));
    port1.start();
    try {
      target.postMessage(request, [port2]);
    } catch {
      finish(null);
    }
  });
}

async function pool(ports, paths, loaded, lanes) {
  const local = [];
  const disabled = new Set();
  const shared = await Promise.all(
    ports.map(async (port) => {
      const snapshot = await exchange(port, { kind: 'list' }, 1000);
      if (!snapshot) return undefined;
      for (const [path, blob] of snapshot) {
        if (paths.has(path)) loaded.set(path, blob);
      }
      return port;
    }),
  );
  async function unpack(path, input) {
    const lane = paths.get(path) % lanes;
    if (disabled.has(lane)) return decompress(input);
    const request = { kind: 'unpack', path, input };
    if (shared[lane]) {
      const blob = await exchange(shared[lane], request, 5000);
      if (blob) return blob;
      shared[lane] = undefined;
    }
    try {
      const target = (local[lane] ??= new Worker(self.location.href));
      const bytes = await exchange(target, request, 5000);
      if (bytes) return bytes;
    } catch {
      // If nested workers are blocked, decode in the compiler worker.
    }
    disabled.add(lane);
    return decompress(input);
  }
  return { unpack, close: () => local.forEach((worker) => worker.terminate()) };
}

async function prepare(paths, lanes, load) {
  let next = 0;
  async function fill() {
    while (next < paths.length) await load(paths[next++]);
  }
  await Promise.all(Array.from({ length: lanes }, fill));
}

function directory(archive) {
  let size = Math.min(8192, archive.size);
  for (;;) {
    const bytes = archive.read(0, size);
    const end = bytes.indexOf(10);
    if (end !== -1)
      return {
        files: JSON.parse(new TextDecoder().decode(bytes.slice(0, end))),
        offset: end + 1,
      };
    if (size === archive.size) throw new Error('Missing Lean library directory.');
    size = Math.min(archive.size, 2 * size);
  }
}

// A browser can refuse to read a Blob slice while the original archive is
// still readable. Keep at most one whole archive for adjacent fallback reads.
function blobReader() {
  const reader = new FileReaderSync();
  let previous, bytes;
  return (source, start, end) => {
    if (source !== previous) {
      try {
        return new Uint8Array(reader.readAsArrayBuffer(source.slice(start, end)));
      } catch (error) {
        if (!(error instanceof DOMException) || error.name !== 'NotReadableError') throw error;
        bytes = new Uint8Array(reader.readAsArrayBuffer(source));
        previous = source;
      }
    }
    return bytes.subarray(start, end);
  };
}

// Lean opens the adjacent .olean, private data and IR of an import in
// succession. Read the group once. Each open node pins only its own slice,
// and a closed group can be collected when Lean moves to the next import.
function mount(paths, loaded) {
  const fs = runtime.FS;
  const read = blobReader();
  let recent, block;
  for (const path of paths) {
    const source = loaded.get(path);
    const archive =
      source instanceof Blob
        ? { size: source.size, read: (start, end) => read(source, start, end) }
        : { size: source.byteLength, read: (start, end) => source.subarray(start, end) };
    const directoryEntry = directory(archive);
    let offset = directoryEntry.offset,
      group;
    for (const [name, size] of directoryEntry.files) {
      const file = '/lib/lean/' + name;
      fs.mkdirTree(file.slice(0, file.lastIndexOf('/')));
      const key = name.split('.')[0];
      if (group?.key !== key) group = { key, start: offset };
      const range = group;
      const at = offset - range.start;
      offset += size;
      range.end = offset;
      const node = fs.create(file, 0o444);
      node.usedBytes = size;
      let opens = 0;
      // Retain MEMFS's read, seek and mmap behavior, supplying its backing
      // array only between the first open and the last close.
      node.stream_ops = {
        ...node.stream_ops,
        open() {
          if (recent !== range) {
            block = archive.read(range.start, range.end);
            recent = range;
          }
          node.contents = block.subarray(at, at + size);
          opens++;
        },
        close() {
          if (--opens === 0) node.contents = null;
        },
      };
    }
    if (offset !== archive.size) throw new Error('Invalid Lean library archive.');
  }
}

async function startCompiler(manifest, files, load) {
  const parts = await Promise.all(manifest.binary.map(load));
  // Blob constructors require private buffers for the local fallback.
  const compiler = new Blob(
    parts.map((part) => (part instanceof Blob ? part : part.slice())),
    {
      type: 'application/wasm',
    },
  );
  files.stage('starting');
  const url = URL.createObjectURL(compiler);
  const glue = new URL(manifest.glue, self.location).href;
  try {
    await new Promise((resolve, reject) => {
      runtime = self.Module = {
        noInitialRun: true,
        locateFile: (name) => (name === 'lean.wasm' ? url : new URL(name, glue).href),
        mainScriptUrlOrBlob: glue,
        INITIAL_MEMORY: 2 ** 31,
        print: line,
        printErr: line,
        onRuntimeInitialized: resolve,
        onAbort: () => reject(new Error('The browser stopped Lean. Reload to try again.')),
      };
      importScripts(glue);
    });
  } finally {
    URL.revokeObjectURL(url);
  }
  // Enter the compiler on a separate Wasm stack where JSPI is available.
  // Deeply nested lowering can exhaust the worker's ordinary call stack.
  compile = WebAssembly.promising
    ? WebAssembly.promising(runtime._lean_wasm_compile)
    : runtime._lean_wasm_compile;
  runtime.FS.mkdirTree('/bin');
  runtime.ENV.LEAN_PATH = '/lib/lean';
  files.stage('library');
}

async function boot({ manifest, loaded, lanes, ports }) {
  const paths = [...manifest.core, ...manifest.library];
  const index = new Map([...manifest.binary, ...paths].map((path, i) => [path, i]));
  const decoders = await pool(ports, index, loaded, lanes);
  if ('caches' in self) cache = await caches.open('omegyu-lean-1').catch(() => undefined);
  const files = await createMeter(manifest, loaded);
  async function load(path) {
    const previous = loaded.get(path);
    if (previous) {
      files.add(files.size(path), true);
      return previous;
    }
    const bytes = await decode(path, files, (data) => decoders.unpack(path, data));
    loaded.set(path, bytes);
    // Shared decoders keep the blobs. The page only holds local buffers.
    if (!(bytes instanceof Blob)) postMessage({ path, bytes });
    return bytes;
  }
  try {
    await Promise.all([startCompiler(manifest, files, load), prepare(paths, lanes, load)]);
  } finally {
    decoders.close();
  }
  mount(paths, loaded);
  files.stage('initializing');
  runtime._lean_initialize_runtime_module();
  runtime._lean_initialize();
  runtime._lean_io_mark_end_initialization();
  runtime._lean_init_task_manager();
  runtime._lean_enable_initializer_execution();
  runtime._emscripten_runtime_keepalive_push();
  checkIO(runtime._lean_init_search_path());
  files.stage('ready');
}

// On wasm32 an IO result has a one-byte tag at offset 7 and its first
// object at offset 8. UInt32 results are boxed, including the exit code.
function checkIO(result) {
  if (runtime.getValue(result + 7, 'i8') !== 0) {
    runtime._lean_io_result_show_error(result);
    throw new Error(failure || 'Lean could not load these imports.');
  }
}
function string(text) {
  const p = runtime.stringToNewUTF8(text);
  const out = runtime._lean_mk_string(p);
  runtime._free(p);
  return out;
}

async function check(name, source) {
  failure = '';
  diagnostics = [];
  completed = [];
  const result = await compile(string(source), string(name + '.lean'));
  checkIO(result);
  const code = runtime.getValue(runtime.getValue(result + 8, 'i32') + 8, 'i32');
  const ok = code === 0 && diagnostics.every((item) => item.severity === 'information');
  return {
    ok,
    diagnostics,
    completed,
    failure: !ok && !diagnostics.length ? failure || 'Lean rejected the file.' : '',
  };
}

self.addEventListener('message', async ({ data, ports }) => {
  if (data.kind === 'unpack') {
    ports[0].postMessage(await decompress(data.input).catch(() => null), []);
    return;
  }
  try {
    if (!runtime) await boot(data);
    response = null;
    switch (data.kind) {
      case 'warm':
        break;
      case 'check':
        progress(data.message);
        response = await check(data.name, data.source);
        break;
      case 'info':
        checkIO(runtime._lean_wasm_info_at(data.line, data.column));
        break;
      case 'complete':
        checkIO(runtime._lean_wasm_complete(data.line, data.column));
        break;
      case 'resolve':
        checkIO(runtime._lean_wasm_resolve_completion(data.index));
        break;
    }
    const usage = runtime.getValue(runtime._emscripten_get_sbrk_ptr(), 'i32') >>> 0;
    postMessage({ response, usage });
  } catch (error) {
    postMessage({
      failure:
        error instanceof RangeError && /stack/i.test(error.message)
          ? 'The browser ran out of stack space while checking this file. Use native Lean for this computation.'
          : error instanceof Error
            ? error.message
            : 'Lean could not check this file.',
    });
  }
});
