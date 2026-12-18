import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { expect, test, vi } from 'vitest';
import { materialize } from '../../scripts/content/cache.ts';
import { projectModules } from '../../scripts/content/imports.ts';
import { workerCount, Workers } from '../../scripts/content/work.ts';

test('the build respects both CPU and memory limits', () => {
  expect(workerCount(4, 16 * 2 ** 30)).toBe(4);
  expect(workerCount(64, 6 * 2 ** 30)).toBe(2);
  expect(workerCount(64, 512 * 2 ** 20)).toBe(1);
  expect(() => new Workers(0)).toThrow(RangeError);
});

test('a queued multithreaded job runs before newer single-threaded jobs, even after failure', async () => {
  const workers = new Workers(2);
  const order: string[] = [];
  const gate = Promise.withResolvers<void>();
  const first = workers.run(async () => {
    order.push('first');
    await gate.promise;
    throw Error('failed');
  });
  const both = workers.run(async () => {
    order.push('both');
    await Promise.resolve();
    order.push('released');
  }, 2);
  const last = workers.run(async () => order.push('last'));
  expect(order).toEqual(['first']);
  gate.resolve();
  await expect(first).rejects.toThrow('failed');
  await Promise.all([both, last]);
  expect(order).toEqual(['first', 'both', 'released', 'last']);
  await expect(workers.run(async () => 0, 3)).rejects.toThrow(RangeError);
});

test('parallel packing bounds buffered inputs and preserves the order of the manifest', async () => {
  const workers = new Workers(2);
  const gate = Promise.withResolvers<void>();
  let buffered = 0;
  let peak = 0;
  function* inputs() {
    for (let i = 0; i < 8; i++) {
      peak = Math.max(peak, ++buffered);
      yield i;
    }
  }
  const result = await workers.map(inputs(), async (value, index) => {
    if (value === 0) await gate.promise;
    if (value === 7) gate.resolve();
    buffered--;
    return [value, index];
  });
  expect(peak).toBe(2);
  expect(result).toEqual(Array.from({ length: 8 }, (_, i) => [i, i]));
});

test('an edit invalidates direct and transitive users while sharing unrelated modules', () => {
  const files: Record<string, string> = {
    'Examples.A': 'import Omegyu.B\nimport Omegyu.C',
    'Omegyu.B': 'public import Omegyu.D',
    'Omegyu.C': 'import Omegyu.D',
    'Omegyu.D': 'import Lean',
    'Tests.E': 'import Std',
  };
  const read = vi.fn((name: string) => files[name]!);
  const before = projectModules(read);
  const a = before.get('Examples.A');
  expect(read).toHaveBeenCalledTimes(4);
  expect(a.imports[0]!.imports[0]).toBe(a.imports[1]!.imports[0]);
  const standalone = before.get('Tests.E');
  files['Omegyu.D'] += '\nexample : True := trivial';
  const after = projectModules(read);
  expect(after.get('Examples.A').key).not.toBe(a.key);
  expect(after.get('Omegyu.B').key).not.toBe(before.get('Omegyu.B').key);
  expect(after.get('Tests.E').key).toBe(standalone.key);
  files['Omegyu.D'] = 'import Examples.A';
  expect(() => projectModules(read).get('Examples.A')).toThrow('Circular Lean import');
});

test('a hit requires the same inputs and all outputs of a successful run', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'omegyu-docs-'));
  const outputs = [join(dir, 'first'), join(dir, 'second')] as const;
  const build = vi.fn(async () => {
    for (const file of outputs) writeFileSync(file, 'valid');
  });
  try {
    expect(await materialize('one', outputs, build)).toBe('built');
    expect(await materialize('one', outputs, build)).toBe('reused');
    expect(build).toHaveBeenCalledTimes(1);
    writeFileSync(outputs[1], 'damaged');
    expect(await materialize('one', outputs, build)).toBe('built');
    rmSync(outputs[0]);
    expect(await materialize('one', outputs, build)).toBe('built');
    expect(await materialize('two', outputs, build)).toBe('built');
    await expect(
      materialize('three', outputs, async () => {
        await build();
        throw Error('failed');
      }),
    ).rejects.toThrow('failed');
    expect(await materialize('two', outputs, build)).toBe('built');
    await expect(
      materialize('four', outputs, async () => {
        writeFileSync(outputs[0], 'partial');
      }),
    ).rejects.toThrow('ENOENT');
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
