import type { ReactNode } from 'react';
import { Code } from '../code';
import playground from '../generated/playground.json';

export function excerpt(text: string, name: string, from?: string, to?: string) {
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

export function listings<T extends string>(files: Record<T, string>) {
  return function Listing({ name, from, to }: { name: T; from?: string; to?: string }) {
    const full = files[name];
    return <Code name={name + '.lean'} text={excerpt(full, name, from, to).trim()} full={full} />;
  };
}

export const Example = listings(playground);

export function topic(title: string, body: ReactNode) {
  const id = title
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, '-')
    .replace(/-$/, '');
  return { id, title, body };
}
