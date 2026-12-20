import { useEffect, useRef, useState, type ReactNode, type RefObject } from 'react';
import { Copy } from './copy';
import { fileTokens, tokenClass, type Language } from './file-syntax';
import type { mountSnippet } from './code-view';

export function Highlighted({ language, text }: { language: Language; text: string }) {
  const parts: ReactNode[] = [];
  let end = 0;
  for (const t of fileTokens(language, text)) {
    parts.push(
      text.slice(end, t.from),
      <span key={t.from} className={tokenClass(language, t.kind)}>
        {text.slice(t.from, t.to)}
      </span>,
    );
    end = t.to;
  }
  parts.push(text.slice(end));
  return <>{parts}</>;
}

type Host = RefObject<HTMLDivElement | null>;
type File = { name: string; text: string };
type Standalone = File & { language: Language };
type Props =
  | (Standalone & { layout: 'readOnly'; actions?: ReactNode })
  | (Standalone & { layout: 'output'; open: boolean })
  | (File & { layout: 'inline'; host: Host; ready: boolean; rows: number; actions?: ReactNode })
  | { layout: 'library' | 'playground' | 'artifact'; host: Host; fallback?: string };

// Load the editor separately so the prerendered example is readable without JavaScript.
function ReadOnly({ name, text, language }: Standalone) {
  const host = useRef<HTMLDivElement>(null);
  const [ready, setReady] = useState(false);
  const numbered = language !== 'shell' && language !== 'ir';
  useEffect(() => {
    let live = true;
    let view: ReturnType<typeof mountSnippet> | undefined;
    void import('./code-view').then(
      ({ mountSnippet }) => {
        if (!live || !host.current) return;
        view = mountSnippet(host.current, name, text, language, numbered);
        setReady(true);
      },
      () => {
        if (live) setReady(false);
      },
    );
    return () => {
      live = false;
      view?.destroy();
    };
  }, [language, name, text, numbered]);
  return (
    <Viewport
      host={host}
      lines={!ready && numbered ? text.split('\n').length : undefined}
      fallback={!ready && <Highlighted language={language} text={text} />}
    />
  );
}

function Viewport({
  host,
  fallback,
  lines,
  rows,
  className = '',
}: {
  host: Host;
  fallback?: ReactNode;
  lines?: number | undefined;
  rows?: number;
  className?: string;
}) {
  return (
    <div
      className={'editor' + className}
      style={rows ? { height: 'calc(' + Math.min(22, rows) * 1.8 + 'em + 36px)' } : undefined}
    >
      {fallback && (
        <pre tabIndex={0} data-lines={lines}>
          <code>{fallback}</code>
        </pre>
      )}
      <div className="editor-host" ref={host} />
    </div>
  );
}

// The workbench and file reader supply their own editor controls and line selection.
export function Snippet(props: Props) {
  switch (props.layout) {
    case 'playground':
    case 'library':
    case 'artifact':
      return (
        <Viewport
          host={props.host}
          fallback={props.fallback}
          className={
            props.layout === 'artifact'
              ? ' source-view artifact-code'
              : props.layout === 'library'
                ? ' source-view'
                : ''
          }
        />
      );
    case 'output':
      // A closed build can contain several large byte strings. Mount on demand.
      return props.open ? (
        <div className="read-only">
          <ReadOnly {...props} />
        </div>
      ) : (
        <pre>{props.text}</pre>
      );
    default:
      return (
        <>
          <div className="file-info">
            <span>{props.name}</span>
            {props.actions}
            <Copy value={props.text} />
          </div>
          {props.layout === 'inline' ? (
            <Viewport host={props.host} rows={props.rows} fallback={!props.ready && props.text} />
          ) : (
            <ReadOnly {...props} />
          )}
        </>
      );
  }
}
