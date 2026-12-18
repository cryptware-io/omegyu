import { execFile } from 'node:child_process';
import { copyFileSync, mkdirSync, readFileSync } from 'node:fs';
import { basename, dirname, join } from 'node:path';
import { promisify } from 'node:util';
import { materialize } from './cache.ts';
import type { Project } from './imports.ts';
import { timed, type Workers } from './work.ts';

// Build all imported modules once. Each file still runs in a fresh process
// with the same search path and warning policy.
export async function nativeLean(
  app: string,
  dependencies: Set<string>,
  modules: Project,
  version: string,
  workers: Workers,
) {
  const cwd = join(app, '../../lean');
  const slots = Math.ceil(workers.limit / 2);
  await timed('Native Lean imports', () =>
    workers.command(
      cwd,
      'lake',
      ['--wfail', 'build', 'docHovers', ...dependencies],
      2400000,
      slots,
    ),
  );
  const { stdout } = await promisify(execFile)(
    'lake',
    ['env', 'printenv', 'LEAN_SYSROOT', 'LEAN_PATH'],
    {
      cwd,
      timeout: 30000,
    },
  );
  const [LEAN_SYSROOT, LEAN_PATH] = stdout.trimEnd().split('\n');
  if (!LEAN_SYSROOT || !LEAN_PATH) throw new Error('Lake did not provide the Lean import paths.');
  const env = { ...process.env, LEAN_SYSROOT, LEAN_PATH };
  const check = (file: string, ...args: string[]) =>
    workers.command(
      cwd,
      join(LEAN_SYSROOT, 'bin/lean'),
      ['-j1', '-DwarningAsError=true', ...(args.length ? ['--run'] : []), file, ...args],
      900000,
      1,
      env,
    );

  // Only cache deterministic drivers whose complete inputs are their source
  // and imports. Checks that consume transaction data run on every build.
  async function report(file: string, dest: string, outputs?: [string, ...string[]]) {
    const name = basename(file, '.lean');
    const driver = modules.source(name, readFileSync(file, 'utf8'));
    const cache = join(app, '.artifacts/reports', name);
    const target = outputs ? dest : dirname(dest);
    const [first, ...others] = outputs ?? [basename(dest)];
    const result = await materialize(
      version + driver.key,
      [join(cache, first), ...others.map((output) => join(cache, output))],
      () => check(file, outputs ? cache : join(cache, first)),
    );
    mkdirSync(target, { recursive: true });
    for (const output of [first, ...others])
      copyFileSync(join(cache, output), join(target, output));
    console.log(name, 'report:', result);
  }
  return { cwd, env, workers, modules, version, check, report };
}

export type NativeLean = Awaited<ReturnType<typeof nativeLean>>;
