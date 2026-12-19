import { filePath } from '../catalog';
import { Code } from '../code';
import sources from '../generated/solidity.json';

type File = keyof typeof sources;

// Resolve excerpts before rendering so search indexes the same lines.
export function solidity(file: File, from: string, to?: string) {
  const source = sources[file];
  const start = source.indexOf(from);
  const end = to ? source.indexOf(to, start) : source.length;
  if (start < 0 || end <= start) throw new Error('Section moved in ' + file + ': ' + from);
  const lines = source.slice(start, end).trimEnd().split('\n');
  const indent = Math.min(...lines.filter((line) => line.trim()).map((line) => line.search(/\S/)));
  const text = lines.map((line) => line.slice(indent)).join('\n');
  return <Code readOnly language="solidity" name={file} text={text} href={filePath(file)} />;
}
