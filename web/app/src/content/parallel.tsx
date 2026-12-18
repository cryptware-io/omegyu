import { Link } from 'react-router';
import { filePath } from '../catalog';
import { Copy } from '../copy';
import { fileTokens } from '../file-syntax';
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
  return <SolidityCode name={file} text={lines.map((line) => line.slice(indent)).join('\n')} />;
}

function SolidityCode({ name, text }: { name: File; text: string }) {
  let end = 0;
  const code = [];
  for (const t of fileTokens(name, text)) {
    code.push(
      text.slice(end, t.from),
      <span key={t.from} className={t.kind}>
        {text.slice(t.from, t.to)}
      </span>,
    );
    end = t.to;
  }
  return (
    <figure className="code solidity-code">
      <figcaption>
        <span>Solidity</span>
        <Link to={filePath(name)} aria-label={'Open ' + name + ' in Artifacts'}>
          {name}
        </Link>
        <Copy value={text} />
      </figcaption>
      <pre tabIndex={0}>
        <code>
          {code}
          {text.slice(end)}
        </code>
      </pre>
    </figure>
  );
}
