import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { digest, materialize } from './cache.ts';
import type { NativeLean } from './native.ts';
import { capture } from './work.ts';

type Hover = [number, number, number, string, [string, number] | null];
const sort = (obj: Record<string, string>) =>
  Object.fromEntries(Object.entries(obj).toSorted(([a], [b]) => a.localeCompare(b, 'en')));

export async function hovers(
  app: string,
  files: Record<string, string>,
  addresses: Record<string, string>,
  listings: Record<string, string>,
  lean: NativeLean,
) {
  const driver = digest(lean.version + readFileSync(join(app, 'scripts/Hovers.lean'), 'utf8'));
  const executable = join(lean.cwd, '.lake/build/bin/docHovers');
  const cache = join(app, '.artifacts/hovers');
  const out = join(app, 'public/sources');
  const aliases = Object.fromEntries(Object.entries(listings).map(([key, name]) => [name, key]));
  const data: Record<string, string> = {};
  let inspected = 0;
  // Start larger files first so the longest jobs overlap. An alias and its
  // module share the same source, extraction and published JSON.
  const names = Object.keys(files).toSorted((a, b) => files[b]!.length - files[a]!.length);
  await lean.workers.map(names, async (name) => {
    const key = aliases[name] ?? name;
    const path = join(cache, name + '.json');
    const input = join(app, 'public', addresses[name]!);
    const result = await materialize(driver + lean.modules.get(name).key, [path], async () => {
      await capture(executable, [input, name, path], lean.cwd, lean.env, 240000);
    });
    if (result === 'built' && ++inspected % 50 === 0)
      console.log('Inspected', inspected, 'Lean files.');
    const rows: Hover[] = JSON.parse(readFileSync(path, 'utf8'));
    for (const row of rows) {
      const link = row[4];
      if (link && !Object.hasOwn(files, link[0])) row[4] = null;
    }
    const json = JSON.stringify(rows);
    const file = 'hover-' + digest(json).slice(0, 20) + '.json';
    writeFileSync(join(out, file), json);
    data[key] = '/sources/' + file;
    data[name] = data[key]!;
  });
  console.log(`Hover files: ${inspected} extracted, ${names.length - inspected} reused.`);
  writeFileSync(
    join(app, 'src/generated/hovers.json'),
    JSON.stringify({ files: sort(data), aliases: sort(aliases) }),
  );
}
