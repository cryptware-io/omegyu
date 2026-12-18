import { execFile } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, readFileSync, renameSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { promisify } from 'node:util';
import { projectImports } from './imports.ts';

const run = promisify(execFile);
const hash = (s: string) => createHash('sha256').update(s).digest('hex').slice(0, 20);
const read = (file: string) => readFileSync(file, 'utf8');
type Hover = [number, number, number, string, [string, number] | null];

const sort = (obj: Record<string, string>) =>
  Object.fromEntries(Object.entries(obj).toSorted(([a], [b]) => a.localeCompare(b, 'en')));

// Cache editor data by compiler, extractor, source and transitive project imports.
export async function hovers(
  app: string,
  version: string,
  catalog: string,
  snippets: Record<string, string>,
  listings: Record<string, string>,
) {
  const project = join(app, '../../lean');
  const driver = join(app, 'scripts/Hovers.lean');
  const cache = join(app, '.artifacts', 'hovers', hash(version + read(driver)));
  const files: Record<string, string> = JSON.parse(catalog);
  const out = join(app, 'public/sources');
  mkdirSync(cache, { recursive: true });
  const aliases: Record<string, string> = {};
  const data: Record<string, string> = {};
  const names = new Set(Object.values(listings));
  const queue = [
    ...Object.keys(snippets),
    ...Object.keys(files).filter((k) => !Object.hasOwn(snippets, k) && !names.has(k)),
  ];
  const stamps = new Map<string, string>();
  function fingerprint(name: string): string {
    const known = stamps.get(name);
    if (known) return known;
    const text = files[name] ?? read(join(project, name.replaceAll('.', '/') + '.lean'));
    const imports = projectImports(text).map(fingerprint);
    const digest = hash(JSON.stringify([name, text, imports]));
    stamps.set(name, digest);
    return digest;
  }
  async function load() {
    while (queue.length) {
      const key = queue.shift()!;
      const name = listings[key] ?? key;
      const path = join(cache, fingerprint(name) + '.json');
      if (!existsSync(path)) {
        console.log('Inspecting', name);
        try {
          await run(
            'lake',
            [
              'env',
              'lean',
              '-j1',
              '-DwarningAsError=true',
              '--run',
              driver,
              Object.hasOwn(snippets, key)
                ? join(out, key + '.lean')
                : join(project, name.replaceAll('.', '/') + '.lean'),
              name,
              path + '.tmp',
            ],
            { cwd: project, timeout: 240000, maxBuffer: 4 * 1024 * 1024 },
          );
        } catch (error) {
          if (error && typeof error === 'object' && 'stdout' in error) console.error(error.stdout);
          throw error;
        }
        renameSync(path + '.tmp', path);
      }
      const rows: Hover[] = JSON.parse(read(path));
      for (const row of rows) {
        const link = row[4];
        if (link && !Object.hasOwn(files, link[0])) row[4] = null;
      }
      const json = JSON.stringify(rows);
      const file = 'hover-' + hash(json) + '.json';
      writeFileSync(join(out, file), json);
      data[key] = '/sources/' + file;
      data[name] = data[key]!;
      if (name !== key) aliases[name] = key;
    }
  }
  await Promise.all(Array.from({ length: 7 }, load));
  writeFileSync(
    join(app, 'src/generated/hovers.json'),
    JSON.stringify({ files: sort(data), aliases: sort(aliases) }),
  );
}
