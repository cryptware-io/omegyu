import { Link } from 'react-router';
import type { Language } from './file-syntax';
import { Snippet } from './snippet';
import { Workbench, type Tools } from './workbench';

type Props = { name: string; text: string } & (
  | { readOnly: true; language: Language; href?: string }
  | { readOnly: false; language: Language; vim?: boolean }
  | ({ readOnly?: false; full: string } & Tools)
);

export function Code(props: Props) {
  const { name, text } = props;
  if ('full' in props) {
    const { full, vim, check, build } = props;
    return (
      <Workbench
        original={full}
        name={name.replace(/\.lean$/, '')}
        excerpt={text}
        vim={vim}
        check={check}
        build={build}
      />
    );
  }
  if (!props.readOnly) {
    return (
      <Workbench
        name={name}
        original={text}
        excerpt={text}
        standalone={props.language}
        vim={props.vim}
      />
    );
  }
  const { language, href } = props;
  return (
    <figure className="workspace inline-editor read-only" data-language={language}>
      <Snippet
        layout="readOnly"
        language={language}
        name={name}
        text={text}
        actions={
          href && (
            <Link to={href} aria-label={'Open ' + name + ' in Artifacts'}>
              Open in Artifacts
            </Link>
          )
        }
      />
    </figure>
  );
}

export function Terminal({ name = 'Terminal', text }: { name?: string; text: string }) {
  return <Code readOnly language="shell" name={name} text={text} />;
}
