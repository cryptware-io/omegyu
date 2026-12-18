import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { basename, dirname } from 'node:path';

export const digest = (data: string | Buffer) => createHash('sha256').update(data).digest('hex');

// A stamp commits to the inputs and every expected output. Clear it before
// running the producer so a partial write or failed check never counts as a hit.
export async function materialize(
  key: string,
  outputs: readonly [string, ...string[]],
  produce: () => Promise<void>,
): Promise<'built' | 'reused'> {
  const stamp = outputs[0] + '.ok';
  const signature = () =>
    digest(
      JSON.stringify([key, ...outputs.map((path) => [basename(path), digest(readFileSync(path))])]),
    );
  if (existsSync(stamp) && outputs.every(existsSync) && readFileSync(stamp, 'utf8') === signature())
    return 'reused';
  mkdirSync(dirname(stamp), { recursive: true });
  rmSync(stamp, { force: true });
  for (const path of outputs) rmSync(path, { force: true });
  await produce();
  writeFileSync(stamp, signature());
  return 'built';
}
