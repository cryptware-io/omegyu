import { isValidElement, type ReactNode } from 'react';
import { chapters, chapterPath, exercises, playgroundPath } from './content/routes';
import artifacts from './generated/files.json';
import { filePath } from './catalog';
import { snippet, type Match } from './search-source';

export type Entry = { title: string; summary: string; path: string; group: string };
export const primary: Entry[] = [
  ...chapters.map((c) => ({ ...c, group: 'Guide', path: chapterPath(c.slug) })),
  {
    title: 'Playground',
    summary: 'Check Lean, deploy in a local EVM and call a contract in your browser.',
    path: '/playground/',
    group: 'Tools',
  },
  {
    title: 'Library',
    summary: 'Browse source files and proofs by directory.',
    path: '/source/',
    group: 'Tools',
  },
  {
    title: 'Artifacts',
    summary: 'Explore the Counter compiler stages, Solidity files and published builds.',
    group: 'Tools',
    path: '/artifacts/',
  },
  ...artifacts.map(({ name, title, group }) => ({
    title: name,
    summary: group + ' / ' + title,
    group: 'Artifacts',
    path: filePath(name),
  })),
  ...exercises.map((ex) => ({
    title: ex.title,
    summary: ex.id + '.lean / ' + ex.description,
    group: 'Playground',
    path: playgroundPath(ex.id),
  })),
];

export async function sections(): Promise<Entry[]> {
  const [{ pages }, { Listing, excerpt }] = await Promise.all([
    import('./content/guide'),
    import('./content/topic'),
  ]);
  // Reuse the guide's checked excerpts so search and reading show the same text.
  function content(node: ReactNode): string {
    if (typeof node === 'string' || typeof node === 'number') return String(node);
    if (Array.isArray(node)) return node.map(content).join(' ');
    if (!isValidElement<{ children?: ReactNode; text?: string }>(node)) return '';
    if (node.type === Listing) {
      const { name, from, to } = node.props as Parameters<typeof Listing>[0];
      return excerpt(name, from, to);
    }
    return node.props.text ?? content(node.props.children);
  }
  return chapters.flatMap((c) =>
    pages[c.slug].map(({ id, title, body }) => ({
      group: c.title,
      title,
      summary: content(body).replace(/\s+/g, ' ').trim(),
      path: chapterPath(c.slug) + '#' + id,
    })),
  );
}

export function search(query: string, topics: Entry[], source: Match[]) {
  const q = query.trim().toLowerCase();
  if (!q) return primary;
  const terms = q.split(/\s+/);
  const hits: Match[] = [];
  function add(entry: Entry, rank: number) {
    hits.push({ entry, rank });
  }
  for (const e of [...primary, ...topics]) {
    const title = e.title.toLowerCase();
    const text = (title + ' ' + e.summary).toLowerCase();
    if (terms.every((t) => text.includes(t)))
      add(
        { ...e, summary: snippet(e.summary, terms) },
        title === q ? 0 : title.includes(q) ? 1 : primary.includes(e) ? 4 : 5,
      );
  }
  return hits
    .concat(source)
    .toSorted((a, b) => a.rank - b.rank)
    .map((h) => h.entry);
}
