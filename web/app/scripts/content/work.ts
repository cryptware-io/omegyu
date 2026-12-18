import { execFile, spawn } from 'node:child_process';
import { availableParallelism, totalmem } from 'node:os';
import { promisify } from 'node:util';

// Lean writes some error diagnostics to stdout. Keep successful per-module
// output out of CI logs, but retain the full diagnostic on failure.
export async function capture(
  bin: string,
  args: string[],
  cwd: string,
  env: NodeJS.ProcessEnv,
  timeout: number,
) {
  try {
    const { stdout } = await promisify(execFile)(bin, args, {
      cwd,
      timeout,
      env: { ...env, LEAN_NUM_THREADS: '1' },
      maxBuffer: 4 * 1024 * 1024,
    });
    return stdout;
  } catch (error) {
    if (error && typeof error === 'object' && 'stdout' in error) console.error(error.stdout);
    throw error;
  }
}

// Allow for Lean's heap, memory-mapped imports and the Node process. A build
// inside a memory-limited container must use the container's budget.
export function workerCount(
  cores = availableParallelism(),
  bytes = process.constrainedMemory() || totalmem(),
) {
  const memory = Math.floor((bytes / 2 ** 30 - 1) / 2.5);
  return Math.max(1, Math.min(cores, memory, 24));
}

// Reserve the whole allocation before starting a multithreaded child. Queued
// tasks wait in order, so small tasks cannot starve the native Lake build.
export class Workers {
  readonly limit: number;
  private available: number;
  private readonly waiting: { slots: number; start: () => void }[] = [];

  constructor(limit = workerCount()) {
    if (!Number.isInteger(limit) || limit < 1) throw new RangeError('Invalid worker count');
    this.limit = this.available = limit;
  }

  async run<T>(task: () => Promise<T>, slots = 1): Promise<T> {
    if (!Number.isInteger(slots) || slots < 1 || slots > this.limit)
      throw new RangeError('Invalid worker count');
    if (this.waiting.length || this.available < slots)
      await new Promise<void>((start) => this.waiting.push({ slots, start }));
    else this.available -= slots;
    try {
      return await task();
    } finally {
      this.available += slots;
      while (this.waiting.length && this.waiting[0]!.slots <= this.available) {
        const next = this.waiting.shift()!;
        this.available -= next.slots;
        next.start();
      }
    }
  }

  command(cwd: string, bin: string, args: string[], timeout: number, slots = 1, env = process.env) {
    return this.run(
      () =>
        new Promise<void>((done, reject) => {
          const child = spawn(bin, args, {
            cwd,
            timeout,
            stdio: 'inherit',
            env: { ...env, LEAN_NUM_THREADS: String(slots) },
          });
          child.on('error', reject);
          child.on('close', (code, signal) => {
            if (code === 0) done();
            else reject(new Error(`${bin} ${args[0]} failed (${signal ?? code}).`));
          });
        }),
      slots,
    );
  }

  // Pull lazily to keep at most one input per worker in memory. Return
  // results in source order even when the tasks finish out of order.
  async map<A, B>(items: Iterable<A>, task: (input: A, index: number) => Promise<B>): Promise<B[]> {
    const iterator = items[Symbol.iterator]();
    const results: B[] = [];
    let position = 0;
    const consume = async () => {
      for (let item = iterator.next(); !item.done; item = iterator.next()) {
        const index = position++;
        const value = item.value;
        results[index] = await this.run(() => task(value, index));
      }
    };
    await Promise.all(Array.from({ length: this.limit }, consume));
    return results;
  }
}

export async function timed<T>(label: string, task: () => Promise<T>): Promise<T> {
  const start = performance.now();
  const result = await task();
  console.log(`${label} took ${((performance.now() - start) / 1000).toFixed(1)}s.`);
  return result;
}
