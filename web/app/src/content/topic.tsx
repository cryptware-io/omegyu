import type { ReactNode } from 'react';
import { Code } from '../code';
import data from '../generated/sources.json';

const { snippets } = data;
type File = keyof typeof snippets;
export function excerpt(name: File, from?: string, to?: string) {
  const text = snippets[name];
  let i = from ? text.indexOf(from) : 0;
  // Keep the author's explanation attached to a theorem excerpt.
  if (from?.startsWith('theorem ') && i > 0) {
    const comment = text.lastIndexOf('/--', i);
    if (comment >= 0 && text.indexOf('-/', comment) === text.slice(0, i).trimEnd().length - 2)
      i = comment;
  }
  const j = to ? text.indexOf(to, i) : text.length;
  if (i < 0 || j <= i) throw new Error('Section moved in ' + name + ': ' + from);
  return text.slice(i, j);
}

export function Listing({ name, from, to }: { name: File; from?: string; to?: string }) {
  const text = excerpt(name, from, to).trim();
  const full = snippets[name];
  return <Code name={name + '.lean'} text={text} full={full} />;
}

export function topic(title: string, body: ReactNode) {
  const id = title
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, '-')
    .replace(/-$/, '');
  return { id, title, body };
}
