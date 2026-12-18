import { createHash } from 'node:crypto';
import { execFile } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { promisify } from 'node:util';
import { gzipSync } from 'node:zlib';
import { projectImports } from './imports.ts';

export const browserVersion = '4.35.0';
const run = promisify(execFile);
const app = resolve(import.meta.dirname, '../..');
const project = resolve(app, '../../lean');
const library = join(app, 'snippets/Library.lean');
const digest = (data: string | Buffer) => createHash('sha256').update(data).digest('hex');

// Rebuild project dependencies at the target word size. Only the compiler's
// reported import closure goes into the published library.
async function compile(root: string, required: ReadonlySet<string>) {
  const native = join(root, 'native/bin/lean');
  const hasNative = existsSync(native);
  const output = join(
    app,
    '.artifacts',
    digest(readFileSync(join(root, 'wasm/bin/lean.wasm'))).slice(0, 16),
  );
  const files = new Map<string, Promise<string>>();
  const waiters: (() => void)[] = [];
  let active = 0;
  async function check(input: string, out?: string) {
    if (active >= (hasNative ? 6 : 2)) await new Promise<void>((ok) => waiters.push(ok));
    active++;
    try {
      const params = ['-j1', '-R', project, ...(out ? ['-o', out] : []), input];
      const { stdout } = await run(
        hasNative ? native : process.execPath,
        hasNative ? params : [join(app, 'scripts/wasm.cjs'), ...params],
        {
          cwd: project,
          timeout: 420000,
          env: { ...process.env, LEAN_PATH: output },
          maxBuffer: 4 * 1024 * 1024,
        },
      );
      return stdout;
    } catch (error) {
      if (error && typeof error === 'object' && 'stdout' in error) console.error(error.stdout);
      throw error;
    } finally {
      active--;
      waiters.shift()?.();
    }
  }
  function dependencies(names: string[]) {
    return Promise.all(
      names.map((mod) => {
        if (!files.has(mod)) files.set(mod, build(mod));
        return files.get(mod)!;
      }),
    );
  }
  async function build(mod: string): Promise<string> {
    const key = mod.replaceAll('.', '/');
    const input = join(project, key + '.lean');
    const data = readFileSync(input, 'utf8');
    const hash = digest(JSON.stringify([data, ...(await dependencies(projectImports(data)))]));
    const out = join(output, key + '.olean');
    const stamp = out + '.ok';
    if (!existsSync(out) || !existsSync(stamp) || readFileSync(stamp, 'utf8') !== hash) {
      mkdirSync(dirname(out), { recursive: true });
      await check(input, out);
      writeFileSync(stamp, hash);
    }
    return hash;
  }
  // The playground has a fixed library. A published file can also import
  // helpers outside that library, even if readers never open the helper.
  const base = readFileSync(library, 'utf8');
  await dependencies(projectImports(base));
  const extra = [...required].filter((name) => !files.has(name)).toSorted();
  await dependencies(extra);
  const entry = join(output, 'Library.lean');
  writeFileSync(entry, [...extra.map((name) => 'import ' + name), base].join('\n'));
  const report = await check(entry);
  const modules = Array.from(report.matchAll(/^module:([\w.]+)$/gm), (x) => x[1]!).toSorted();
  if (!modules.includes('Omegyu')) throw new Error('Missing browser imports');
  return { modules, output };
}

export async function browser(runtime: string, generated: string, required: ReadonlySet<string>) {
  const root = process.env.OMEGYU_BROWSER_LEAN;
  if (!root)
    throw new Error('Run the site build in nix develop .#docs to load the browser toolchain.');
  const { modules, output } = await compile(root, required);
  const wasm = join(root, 'wasm');
  const save = (data: Buffer, ext: string) => {
    const file = digest(data).slice(0, 24) + '.' + ext;
    writeFileSync(join(runtime, file), data);
    return '/runtime/' + file;
  };
  const glue = save(readFileSync(join(wasm, 'bin/lean.js')), 'js');
  const machine = readFileSync(join(wasm, 'bin/lean.wasm'));
  const chunk = 12 * 1024 * 1024;
  let bytes = 0;
  const sizes: Record<string, number> = {};
  function pack(data: Buffer) {
    const compressed = gzipSync(data, { level: 4 });
    if (compressed.length >= 25 * 1024 * 1024)
      throw new Error('WebAssembly asset exceeds the file size limit');
    bytes += compressed.length;
    const path = save(compressed, 'bin');
    sizes[path] = compressed.length;
    return path;
  }
  const binary: string[] = [];
  for (let i = 0; i < machine.length; i += chunk) binary.push(pack(machine.subarray(i, i + chunk)));

  const groups = { core: [] as string[], library: [] as string[] };
  let coreBytes = 0;
  for (const key of ['core', 'library'] as const) {
    let rows: [string, number][] = [];
    let buffers: Buffer[] = [];
    let size = 0;
    function flush() {
      if (!rows.length) return;
      const header = Buffer.from(JSON.stringify(rows) + '\n');
      groups[key].push(pack(Buffer.concat([header, ...buffers])));
      buffers = [];
      rows = [];
      size = 0;
    }
    for (const name of modules) {
      if ((name === 'Init' || name.startsWith('Init.')) !== (key === 'core')) continue;
      const path = name.replaceAll('.', '/');
      const base = /^(Omegyu|Examples|Tests)(?:\.|$)/.test(name) ? output : join(wasm, 'lib/lean');
      for (const ext of ['.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig']) {
        const f = join(base, path + ext);
        if (ext !== '.olean' && !existsSync(f)) continue;
        const data = readFileSync(f);
        if (size + data.length > chunk) flush();
        rows.push([path + ext, data.length]);
        buffers.push(data);
        size += data.length;
      }
    }
    flush();
    if (key === 'core') coreBytes = bytes;
  }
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
  console.log('Packaged', modules.length, 'Lean modules for browser checks.');
}
