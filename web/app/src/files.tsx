import { useEffect, useEffectEvent, useMemo, useRef, useState } from 'react';
import { Link } from 'react-router';
import { Compartment } from '@codemirror/state';
import { EditorView, keymap } from '@codemirror/view';
import { defaultKeymap } from '@codemirror/commands';
import { search, searchKeymap, openSearchPanel } from '@codemirror/search';
import { artifactPath } from './content/site';
import files from './generated/files.json';
import counter from './generated/counter.json';
import { filePath, sourcePath, usePageQuery } from './catalog';
import { Copy } from './copy';
import { FileContent, FileReader, type LineControls } from './file-reader';
import { numberedLines, selectLines } from './lines';
import { compactWords, displayFile, fileLanguage } from './file-syntax';
import { codeView } from './code-view';
import { Snippet } from './snippet';
import { Arrow } from './arrow';
import { FileBrowser, type DocumentLink } from './explorer';

type FileEntry = (typeof files)[number];
const groups = [
  'Counter',
  'Solidity',
  'Omegyu builds',
  'Solidity builds',
  'OpenZeppelin',
  'Browser',
];
const ordered = groups.map((title) => ({
  title,
  items: files
    .filter((f) => f.group === title)
    .toSorted((a, b) => (title === 'Counter' ? 0 : a.name.localeCompare(b.name, 'en'))),
}));
const initialFile = 'Counter.ir.txt';

const artifacts: DocumentLink[] = ordered.flatMap(({ title, items }) =>
  items.map((file) => ({
    folders: [title],
    name: file.name,
    title: file.title,
    href: filePath(file.name),
  })),
);

function Related({ file }: { file: FileEntry }) {
  const { name, group } = file;
  const contract = name.split('.')[0]!;
  const lean = files.find((item) => item.name === contract + '.json');
  const sol = files.find((item) => item.name === contract + '.sol');
  const links: [string, string][] = [];
  if (group === 'Counter') {
    if (name === 'Counter.assembly.txt')
      links.push(['Optimized assembly', filePath('Counter.assembly.optimized.txt')]);
    if (name === 'Counter.assembly.optimized.txt')
      links.push(['Original assembly', filePath('Counter.assembly.txt')]);
    links.push(['Counter.lean', filePath('Counter.lean')]);
    if (name === 'Trace.json') links.push(['Trace.lean', filePath('Trace.lean')]);
    links.push(
      name === 'Trace.json'
        ? ['Step through trace', '/docs/execution/']
        : ['Compiler guide', '/docs/compiler/'],
    );
  } else if (name === 'benchmark.json') {
    links.push(['Compare builds', '/docs/benchmarks/']);
  } else if (group === 'Browser') {
    links.push(['Browser guide', '/docs/']);
  } else {
    for (const dep of file.imports ?? []) links.push([dep, filePath(dep)]);
    if (lean?.module)
      links.push([lean.module.split('.').at(-1) + '.lean', sourcePath(lean.module)]);
    if (sol && name !== sol.name) links.push([sol.name, filePath(sol.name)]);
    if (sol && lean && name !== lean.name) links.push(['Lean build', filePath(lean.name)]);
    if (sol && lean && !name.endsWith('.sol.json'))
      links.push(['Solidity build', filePath(sol.name + '.json')]);
  }
  return (
    <nav className="file-relations" aria-label="Related files">
      {links.map(([label, path]) => (
        <Link key={path} to={path}>
          {label} <Arrow />
        </Link>
      ))}
      {group === 'OpenZeppelin' && <a href="/openzeppelin-LICENSE.txt">MIT license</a>}
    </nav>
  );
}

function DocumentView({
  name,
  text,
  lines,
  wrap,
  editorRef,
}: {
  name: string;
  text: string;
  lines: LineControls;
  wrap: boolean;
  editorRef: React.RefObject<EditorView | null>;
}) {
  const host = useRef<HTMLDivElement>(null);
  const wrapping = useMemo(() => new Compartment(), []);
  const attach = useEffectEvent(lines.mount);
  const pick = useEffectEvent(lines.pick);
  const clear = useEffectEvent(lines.clear);
  useEffect(() => {
    const view = codeView({
      parent: host.current!,
      doc: text,
      language: fileLanguage(name),
      name,
      readOnly: true,
      gutter: numberedLines({ pick, clear }),
      extensions: [
        wrapping.of([]),
        search({ top: true }),
        keymap.of([...searchKeymap, ...defaultKeymap]),
      ],
    });
    editorRef.current = view;
    attach({ select: (range, reveal) => selectLines(view, range, reveal) });
    return () => {
      attach(null);
      editorRef.current = null;
      view.destroy();
    };
  }, [editorRef, name, text, wrapping]);
  useEffect(() => {
    editorRef.current?.dispatch({
      effects: wrapping.reconfigure(wrap ? EditorView.lineWrapping : []),
    });
  }, [editorRef, wrap, wrapping]);
  return <Snippet layout="artifact" host={host} fallback={name === initialFile ? text : ''} />;
}

function Contents({ file, raw, url }: { file: FileEntry; raw: string; url: string }) {
  const { name } = file;
  const { text, jumps } = useMemo(() => displayFile(name, raw), [name, raw]);
  const listing = file.group === 'Counter' && name.endsWith('.txt');
  const [compact, setCompact] = useState(listing);
  const editorRef = useRef<EditorView | null>(null);
  const [wrap, setWrap] = useState(
    name.endsWith('.txt') || name.endsWith('.sol') || name === 'Trace.json',
  );
  return (
    <FileReader
      text={text}
      path={(a, b) => filePath(name, a, b)}
      actions={
        <>
          <Copy value={raw} label="Copy file" />
          <a href={url} download={name}>
            Download <Arrow direction="down" />
          </a>
        </>
      }
    >
      {(lines) => (
        <>
          <div className="document-tools">
            {jumps.length > 0 && (
              <select
                value=""
                aria-label="Jump to section"
                onChange={(e) => lines.goTo(Number(e.currentTarget.value))}
              >
                <option value="" disabled>
                  Jump to...
                </option>
                {jumps.map(({ line, label }) => (
                  <option value={line} key={line}>
                    {label} (L{line})
                  </option>
                ))}
              </select>
            )}
            <button
              onClick={() => {
                if (editorRef.current) openSearchPanel(editorRef.current);
              }}
            >
              Find
            </button>
            {listing && (
              <button
                aria-pressed={compact}
                title="Shorten namespaces and hide leading zeroes in 256-bit words"
                onClick={() => setCompact(!compact)}
              >
                Compact
              </button>
            )}
            <button aria-pressed={wrap} onClick={() => setWrap(!wrap)}>
              Wrap lines
            </button>
          </div>
          <DocumentView
            text={compact ? compactWords(text) : text}
            name={name}
            lines={lines}
            editorRef={editorRef}
            wrap={wrap}
          />
        </>
      )}
    </FileReader>
  );
}

function Reader({ file }: { file: FileEntry }) {
  const url = artifactPath(file);
  return (
    <FileContent
      url={url}
      download={file.name}
      initial={file.name === initialFile ? counter.ir : undefined}
    >
      {(raw) => <Contents raw={raw} url={url} file={file} />}
    </FileContent>
  );
}

export default function Files() {
  const name = new URLSearchParams(usePageQuery()).get('file') ?? initialFile;
  const file = files.find((f) => f.name === name);
  return (
    <main className="wrap files" data-file={name} data-language={fileLanguage(name)}>
      <FileBrowser
        section="Artifacts"
        files={artifacts}
        active={filePath(name)}
        heading={
          file ? (
            <>
              <div className="file-name">
                <div className="crumbs">
                  <span>{file.group}</span>
                  {file.name !== file.title && <span>{file.title}</span>}
                </div>
                <h1>{file.name}</h1>
              </div>
              <Related file={file} />
            </>
          ) : (
            <h1>File not found</h1>
          )
        }
      >
        {file ? (
          <Reader key={file.name} file={file} />
        ) : (
          <p>Select a published file to continue.</p>
        )}
      </FileBrowser>
    </main>
  );
}
