import { Copy } from './copy';
import { Workbench } from './workbench';

export function Code({ text, name, full }: { name: string; text: string; full?: string }) {
  if (full) return <Workbench original={full} name={name.replace(/\.lean$/, '')} excerpt={text} />;
  return (
    <figure className="code">
      <figcaption>
        <span>{name}</span>
        <Copy value={text} />
      </figcaption>
      <pre tabIndex={0}>
        <code>{text}</code>
      </pre>
    </figure>
  );
}
