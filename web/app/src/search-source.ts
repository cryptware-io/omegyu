import { sourcePath, type Modules } from './catalog';
import type { Entry } from './search-index';

export type Match = { entry: Entry; rank: number };

export function indexModules(files: Modules) {
  return Object.entries(files).map(([name, text]) => ({
    name,
    text,
    lower: text.toLowerCase(),
    key: name.toLowerCase(),
  }));
}

export function snippet(text: string, terms: string[]) {
  const lower = text.toLowerCase();
  const positions = terms.map((t) => lower.indexOf(t)).filter((i) => i >= 0);
  const start = Math.max(0, (positions.length ? Math.min(...positions) : 0) - 44);
  return (
    (start ? '...' : '') + text.slice(start, start + 154) + (text.length > start + 154 ? '...' : '')
  );
}

// Keep module names ahead of equally ranked line matches. The UI merges
// these with guide and artifact matches without scanning any source text.
export function searchSource(query: string, modules: ReturnType<typeof indexModules>): Match[] {
  const q = query.toLowerCase().trim();
  if (!q) return [];
  const terms = q.split(/\s+/);
  const files: Match[] = [];
  const sourceHits: Match[] = [];
  for (const { name, key, text, lower } of modules) {
    const find = terms.filter((t) => !key.includes(t));
    if (!find.length) {
      files.push({
        entry: {
          title: name,
          group: 'Source',
          summary: 'Open the Lean module',
          path: sourcePath(name),
        },
        rank: key === q || key.endsWith('.' + q) ? 2 : 6,
      });
      continue;
    }
    if (!find.every((t) => lower.includes(t))) continue;
    // Locate lines only within matching modules. Keep the best hit per module.
    let start = lower.indexOf(find[0]!),
      best = Infinity,
      offset = 0;
    while (start >= 0) {
      const begin = lower.lastIndexOf('\n', start) + 1;
      const end = lower.indexOf('\n', start);
      const line = lower.slice(begin, end < 0 ? undefined : end);
      if (find.every((t) => line.includes(t))) {
        const decl = line.match(
          /\b(?:theorem|lemma|def|structure|abbrev|inductive|class|instance)\s+(\S+)/,
        )?.[1];
        const rank =
          decl && (decl === q || decl.endsWith('.' + q))
            ? 2
            : decl && find.some((t) => decl.includes(t))
              ? 3
              : 7;
        if (rank < best) {
          best = rank;
          offset = begin;
        }
        if (rank === 2) break;
      }
      if (end < 0) break;
      start = lower.indexOf(find[0]!, end + 1);
    }
    if (best === Infinity) continue;
    const number = text.slice(0, offset).split('\n').length;
    const end = text.indexOf('\n', offset);
    sourceHits.push({
      rank: best,
      entry: {
        title: name,
        group: 'Source / L' + number,
        summary: snippet(text.slice(offset, end < 0 ? undefined : end).trim(), find),
        path: sourcePath(name, number),
      },
    });
  }
  return files.concat(sourceHits);
}
