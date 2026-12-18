import { useEffect, useMemo, useRef, useState, type ReactNode } from 'react';
import { Link } from 'react-router';
import { WorkspaceTitle } from './workspace-title';
import { Arrow } from './arrow';

export type DocumentLink = {
  folders: string[];
  name: string;
  href: string;
  title?: string;
};
type Directory = {
  dirs: Map<string, Directory>;
  entries: DocumentLink[];
  count: number;
  current: boolean;
};
function directory(): Directory {
  return { dirs: new Map(), entries: [], count: 0, current: false };
}

// Both browsers index the public path, independently of where a file is hosted.
function organize(files: DocumentLink[], active: string, query: string) {
  const root = directory();
  const words = query.replaceAll('/', '.').split(/\s+/);
  for (const file of files) {
    if (query) {
      const path = (
        [...file.folders, file.name].join('.') +
        ' ' +
        (file.title ?? '')
      ).toLowerCase();
      if (!words.every((w) => path.includes(w))) continue;
    }
    root.count++;
    let tree = root;
    for (const dir of file.folders) {
      if (!tree.dirs.has(dir)) tree.dirs.set(dir, directory());
      tree = tree.dirs.get(dir)!;
      tree.count++;
      if (active === file.href) tree.current = true;
    }
    tree.entries.push(file);
  }
  return root;
}

function FileIcon({ name }: { name: string }) {
  const ext = name.split('.').at(-1);
  return (
    <svg
      viewBox="0 0 20 20"
      aria-hidden="true"
      className={'file-icon ext-' + ext}
      fill="none"
      stroke="currentColor"
      strokeWidth="1.5"
      strokeLinejoin="round"
    >
      <path d="M4 2h8l4 4v12H4zM12 2v4h4" />
      {ext === 'lean' ? (
        <path d="M8 8h1l2 7M7 15l3-4" />
      ) : ext === 'sol' ? (
        <path d="M10 8l2 3-2 4-2-3z" />
      ) : ext === 'json' ? (
        <path d="M9 8H8v2l-1 1 1 1v2h1M11 8h1v2l1 1-1 1v2h-1" />
      ) : (
        <path d="M7 9h6m-6 3h6m-6 3h4" />
      )}
    </svg>
  );
}

type BranchProps = { tree: Directory; active: string; searching: boolean; picked: () => void };
// Mount only visible subtrees. Keep the path to a directly linked file
// available on the first render, before native details toggle events fire.
function Folder({ label, ...props }: BranchProps & { label: string }) {
  const child = props.tree;
  const selected = props.searching || child.current;
  const [open, setOpen] = useState(false);
  return (
    <details open={selected} onToggle={(event) => setOpen(event.currentTarget.open)}>
      <summary>
        <Arrow />
        <svg
          viewBox="0 0 20 20"
          className="folder-icon"
          aria-hidden="true"
          stroke="currentColor"
          fill="none"
          strokeWidth="1.45"
          strokeLinejoin="round"
        >
          <path d="M2 4h6l2 2h8v10H2zM2 8h16" />
        </svg>
        <span>{label}</span>
        <small>{child.count}</small>
      </summary>
      {(open || selected) && (
        <div className="children">
          <Branch {...props} tree={child} />
        </div>
      )}
    </details>
  );
}

function Branch(props: BranchProps) {
  const { tree, active, picked } = props;
  return (
    <>
      {Array.from(tree.dirs, ([key, child]) => (
        <Folder key={key} label={key} {...props} tree={child} />
      ))}
      {tree.entries.map((file) => (
        <Link
          key={file.href}
          to={file.href}
          aria-current={file.href === active ? 'page' : undefined}
          aria-label={
            file.title && file.title !== file.name ? file.name + ' / ' + file.title : undefined
          }
          title={[...file.folders, file.name].join('/')}
          onClick={picked}
        >
          <FileIcon name={file.name} />
          <span>{file.name}</span>
        </Link>
      ))}
    </>
  );
}

export function FileBrowser({
  section,
  files,
  active,
  heading,
  children,
}: {
  section: 'Library' | 'Artifacts';
  files: DocumentLink[];
  active: string;
  heading: ReactNode;
  children: ReactNode;
}) {
  const [expanded, expand] = useState(false);
  const [filter, setFilter] = useState('');
  const panel = useRef<HTMLDivElement>(null);
  const query = filter.trim().toLowerCase();
  const tree = useMemo(() => organize(files, active, query), [files, active, query]);
  const picked = () => {
    expand(false);
    setFilter('');
  };
  useEffect(() => {
    const pane = panel.current!;
    if (!tree.count || (!expanded && !pane.clientHeight)) return;
    if (query) {
      pane.scrollTop = 0;
      return;
    }
    const target = pane.querySelector<HTMLElement>('a[aria-current]');
    if (!target) return;
    for (let el = target.parentElement; el && el !== pane; el = el.parentElement) {
      if (el instanceof HTMLDetailsElement) el.open = true;
    }
    const y = target.getBoundingClientRect().top - pane.getBoundingClientRect().top;
    if (y < 0 || y + target.offsetHeight > pane.clientHeight)
      pane.scrollTop += y - pane.clientHeight / 3;
  }, [tree, query, expanded]);
  return (
    <div className="library-layout">
      <header className="browser-title">
        <WorkspaceTitle name={section} />
        <button
          className="tree-toggle"
          aria-expanded={expanded}
          aria-controls="file-tree"
          onClick={() => expand(!expanded)}
        >
          {expanded ? 'Hide files' : 'Browse files'} <Arrow direction="down" />
        </button>
      </header>
      <nav
        id="file-tree"
        className={'explorer' + (expanded ? ' expanded' : '')}
        aria-label="File explorer"
      >
        <div className="filter-files">
          <svg
            viewBox="0 0 20 20"
            aria-hidden="true"
            stroke="currentColor"
            fill="none"
            strokeWidth="1.6"
          >
            <circle cx="8" cy="8" r="5.8" />
            <path d="m12 12 6 6" />
          </svg>
          <input
            type="search"
            placeholder="Filter files"
            aria-label="Filter files"
            value={filter}
            onChange={(e) => setFilter(e.target.value)}
          />
          <span aria-live="polite">{tree.count}</span>
        </div>
        <div className="file-scroll" ref={panel}>
          {tree.count ? (
            <Branch
              key={query ? 'matches' : 'all'}
              tree={tree}
              active={active}
              searching={!!query}
              picked={picked}
            />
          ) : (
            <p>No matching files.</p>
          )}
        </div>
      </nav>
      <header className="file-heading">{heading}</header>
      <section className="reader">{children}</section>
    </div>
  );
}
