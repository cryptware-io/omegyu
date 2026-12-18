import { existsSync, readFileSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { promisify } from 'node:util';
import { gzip } from 'node:zlib';
import { digest, materialize } from './cache.ts';
import { projectImports, type Module, type Project } from './imports.ts';
import { capture, timed, type Workers } from './work.ts';

export const browserVersion = '4.35.0';
const compress = promisify(gzip);
const app = resolve(import.meta.dirname, '../..');
const project = resolve(app, '../../lean');
const library = join(app, 'snippets/Library.lean');

// Each module waits for its imports. Reserve a worker only while Lean runs.
async function compile(
  root: string,
  machine: Buffer,
  required: ReadonlySet<string>,
  sources: Project,
  workers: Workers,
) {
  const native = join(root, 'native/bin/lean');
  const hasNative = existsSync(native);
  const output = join(app, '.artifacts', 'browser', digest(root + digest(machine)).slice(0, 16));
  const files = new Map<string, Promise<void>>();
  const slots = hasNative ? 1 : Math.ceil(workers.limit / 2);
  let built = 0;
  function check(input: string, out?: string) {
    const params = ['-j1', '-R', project, ...(out ? ['-o', out] : []), input];
    return workers.run(
      () =>
        capture(
          hasNative ? native : process.execPath,
          hasNative ? params : [join(app, 'scripts/wasm.cjs'), ...params],
          project,
          { ...process.env, LEAN_PATH: output },
          420000,
        ),
      slots,
    );
  }
  function schedule(mod: Module): Promise<void> {
    if (!files.has(mod.name)) files.set(mod.name, build(mod));
    return files.get(mod.name)!;
  }
  async function build(mod: Module) {
    await Promise.all(mod.imports.map(schedule));
    const key = mod.name.replaceAll('.', '/');
    const input = join(project, key + '.lean');
    const out = join(output, key + '.olean');
    const result = await materialize(mod.key, [out], async () => {
      await check(input, out);
    });
    if (result === 'built' && ++built % 50 === 0)
      console.log('Compiled', built, 'browser modules.');
  }
  const base = readFileSync(library, 'utf8');
  const pending = projectImports(base).map((name) => schedule(sources.get(name)));
  // Include helpers imported only by published files. Always ask Lean for the
  // final import closure, even when all of the module files came from a cache.
  const extra = [...required].filter((name) => !files.has(name)).toSorted();
  await Promise.all([...pending, ...extra.map((name) => schedule(sources.get(name)))]);
  console.log(`Browser modules: ${built} built, ${files.size - built} reused.`);
  const entry = join(output, 'Library.lean');
  writeFileSync(entry, [...extra.map((name) => 'import ' + name), base].join('\n'));
  const report = await check(entry);
  const modules = Array.from(report.matchAll(/^module:([\w.]+)$/gm), (x) => x[1]!).toSorted();
  if (!modules.includes('Omegyu')) throw new Error('Missing browser imports');
  return { modules, output };
}

export async function browser(
  root: string,
  runtime: string,
  generated: string,
  required: ReadonlySet<string>,
  sources: Project,
  workers: Workers,
) {
  const wasm = join(root, 'wasm');
  const save = (data: Buffer, ext: string) => {
    const file = digest(data).slice(0, 24) + '.' + ext;
    writeFileSync(join(runtime, file), data);
    return '/runtime/' + file;
  };
  const glue = save(readFileSync(join(wasm, 'bin/lean.js')), 'js');
  const machine = readFileSync(join(wasm, 'bin/lean.wasm'));
  const chunk = 12 * 1024 * 1024;
  let packed = 0;
  async function pack(data: Buffer, path: string) {
    const level = 4;
    const key = [process.versions.zlib, level, digest(data)].join(':');
    const result = await materialize(key, [path], async () => {
      writeFileSync(path, await compress(data, { level }));
    });
    if (result === 'built') packed++;
    const compressed = readFileSync(path);
    if (compressed.length >= 25 * 1024 * 1024)
      throw new Error('WebAssembly asset exceeds the file size limit');
    return { path: save(compressed, 'bin'), size: compressed.length };
  }
  function archive(name: string, chunks: Iterable<Buffer>) {
    return workers.map(chunks, (data, index) =>
      pack(data, join(app, '.artifacts/packed', name + '-' + index)),
    );
  }
  // The machine code is independent of the project's module graph.
  const [{ modules, output }, machineFiles] = await Promise.all([
    timed('Browser compilation', () => compile(root, machine, required, sources, workers)),
    archive(
      'binary',
      Array.from({ length: Math.ceil(machine.length / chunk) }, (_, i) =>
        machine.subarray(i * chunk, (i + 1) * chunk),
      ),
    ),
  ]);
  const started = performance.now();
  function* moduleChunks(core: boolean) {
    let rows: [string, number][] = [];
    let buffers: Buffer[] = [];
    let size = 0;
    function flush() {
      const header = Buffer.from(JSON.stringify(rows) + '\n');
      const buffer = Buffer.concat([header, ...buffers]);
      buffers = [];
      rows = [];
      size = 0;
      return buffer;
    }
    for (const name of modules) {
      if ((name === 'Init' || name.startsWith('Init.')) !== core) continue;
      const path = name.replaceAll('.', '/');
      const base = /^(Omegyu|Examples|Tests)(?:\.|$)/.test(name) ? output : join(wasm, 'lib/lean');
      for (const ext of ['.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig']) {
        const f = join(base, path + ext);
        if (ext !== '.olean' && !existsSync(f)) continue;
        const data = readFileSync(f);
        if (rows.length && size + data.length > chunk) yield flush();
        rows.push([path + ext, data.length]);
        buffers.push(data);
        size += data.length;
      }
    }
    if (rows.length) yield flush();
  }
  const [coreFiles, libraryFiles] = await Promise.all([
    archive('core', moduleChunks(true)),
    archive('library', moduleChunks(false)),
  ]);
  // Count the boot files in manifest order, independently of which
  // compression worker finishes first.
  let bytes = 0;
  const sizes: Record<string, number> = {};
  const record = ({ path, size }: { path: string; size: number }) => {
    bytes += size;
    sizes[path] = size;
    return path;
  };
  const binary = machineFiles.map(record);
  const core = coreFiles.map(record);
  const coreBytes = bytes;
  const groups = { core, library: libraryFiles.map(record) };
  const total = binary.length + core.length + groups.library.length;
  console.log(`Browser chunks: ${packed} compressed, ${total - packed} reused.`);
  const license = readFileSync(join(wasm, 'LICENSE'));
  writeFileSync(join(runtime, 'Lean-LICENSE.txt'), license);
  const worker = save(readFileSync(join(app, 'scripts/worker.js')), 'js');
  writeFileSync(join(runtime, 'imports.txt'), modules.join('\n') + '\n');
  // Shared decoders live as long as their tabs. A new deployment gets a
  // separate pool if either code or the library inventory changes.
  const pool = digest(JSON.stringify({ worker, glue, binary, ...groups })).slice(0, 24);
  const manifest = {
    pool,
    ...groups,
    binary,
    worker,
    glue,
    bytes,
    sizes,
    coreBytes,
    version: browserVersion,
    modules: modules.length,
  };
  writeFileSync(join(generated, 'checker.json'), JSON.stringify(manifest));
  console.log(
    'Packaged',
    modules.length,
    'Lean modules in',
    ((performance.now() - started) / 1000).toFixed(1),
    'seconds.',
  );
}
