import { useCallback, useEffect, useMemo, useRef, useState } from 'react';
import { Arrow } from './arrow';
import { Link } from 'react-router';
import catalog from './generated/index.json';
import { search, sections, type Entry } from './search-index';
import type { Match } from './search-source';

type Reply = { query: string; matches: Match[] };

// Keep at most one query in flight. If the user keeps typing, skip directly
// to the latest text and ignore replies for superseded queries.
function useSourceSearch(query: string) {
  const worker = useRef<Worker | null>(null);
  const [status, change] = useState<'idle' | 'loading' | 'ready' | 'failed'>('idle');
  const [reply, receive] = useState<Reply>();
  const busy = useRef(false);
  const start = useCallback(() => {
    if (worker.current) return;
    change('loading');
    function failed() {
      worker.current?.terminate();
      worker.current = null;
      change('failed');
      busy.current = false;
    }
    try {
      const w = new Worker(new URL('./search-worker.ts', import.meta.url), { type: 'module' });
      worker.current = w;
      w.addEventListener('error', failed);
      w.addEventListener('messageerror', failed);
      w.addEventListener(
        'message',
        ({ data }: MessageEvent<Reply | { ready: true } | { failed: true }>) => {
          if ('failed' in data) return failed();
          if ('ready' in data) return change('ready');
          busy.current = false;
          receive(data);
        },
      );
    } catch {
      failed();
    }
  }, []);
  useEffect(
    () => () => {
      worker.current?.terminate();
      worker.current = null;
    },
    [],
  );
  const waiting = !!query.trim() && query !== reply?.query;
  useEffect(() => {
    if (status === 'ready' && query.trim() && query !== reply?.query && !busy.current) {
      busy.current = true;
      worker.current!.postMessage(query, []);
    }
  }, [query, status, reply]);
  return { start, status, waiting, hits: waiting ? undefined : reply?.matches };
}

function highlight(text: string, query: string) {
  const term = query
    .trim()
    .split(/\s+/)
    .find((t) => text.toLowerCase().includes(t.toLowerCase()));
  if (!term) return text;
  const at = text.toLowerCase().indexOf(term.toLowerCase());
  return (
    <>
      {text.slice(0, at)}
      <mark>{text.slice(at, at + term.length)}</mark>
      {text.slice(at + term.length)}
    </>
  );
}

export function Search() {
  const dialog = useRef<HTMLDialogElement>(null);
  const input = useRef<HTMLInputElement>(null);
  const [opened, display] = useState(false);
  const [query, setQuery] = useState('');
  const [active, select] = useState(0);
  const [limit, show] = useState(24);
  const [topics, list] = useState<Entry[]>([]);
  const { start, status, waiting, hits } = useSourceSearch(query);
  const [failure, fail] = useState(false);

  const results = useMemo(() => search(query, topics, hits ?? []), [query, topics, hits]);
  const matches = opened ? results.slice(0, limit) : [];
  const open = useCallback(() => {
    display(true);
    setQuery('');
    select(0);
    show(24);
    fail(false);
    if (!dialog.current?.open) dialog.current?.showModal();
    input.current?.focus();
    if (!topics.length)
      void sections()
        .then(list)
        .catch(() => fail(true));
    start();
  }, [topics, start]);
  useEffect(() => {
    function key(e: KeyboardEvent) {
      if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === 'k') {
        e.preventDefault();
        e.stopPropagation();
        open();
      }
    }
    window.addEventListener('keydown', key, true);
    return () => window.removeEventListener('keydown', key, true);
  }, [open]);
  useEffect(() => {
    if (dialog.current?.open)
      document.getElementById('option-' + active)?.scrollIntoView({ block: 'nearest' });
  }, [active]);
  return (
    <>
      <button
        className="search-open"
        onClick={open}
        aria-label="Search documentation and source"
        aria-keyshortcuts="Control+k Meta+k"
      >
        <svg
          width="18"
          height="18"
          viewBox="0 0 24 24"
          fill="none"
          stroke="currentColor"
          strokeWidth="1.8"
          aria-hidden="true"
        >
          <circle cx="10" cy="10" r="7" />
          <path d="m15 15 6 6" />
        </svg>
        <span>Search</span>
        <kbd>Ctrl+K</kbd>
      </button>
      <dialog ref={dialog} aria-label="Search pages" onClose={() => display(false)} closedby="any">
        <div className="search-row">
          <input
            type="search"
            ref={input}
            value={query}
            onChange={(e) => {
              dialog.current?.querySelector('.results')?.scrollTo(0, 0);
              setQuery(e.target.value);
              select(0);
              show(24);
            }}
            placeholder="Find a topic, file, or theorem"
            aria-label="Search pages"
            aria-controls="search-items"

            onKeyDown={(e) => {
              if (e.key === 'Escape') {
                e.preventDefault();
                dialog.current?.close();
                return;
              }
              if (!matches.length) return;
              if (e.key === 'Enter') {
                e.preventDefault();
                document.getElementById('option-' + active)?.click();
              }
              if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
                e.preventDefault();
                const step = e.key === 'ArrowDown' ? 1 : -1;
                if (active + step === limit && limit < results.length) {
                  show(limit + 24);
                  select(limit);
                } else select((active + step + matches.length) % matches.length);
              }
            }}
          />
          <button onClick={() => dialog.current?.close()}>Esc</button>
        </div>
        <div className="search-meta" aria-live="polite">
          {failure || status === 'failed'
            ? 'Some results are unavailable. Reopen to retry.'
            : status !== 'ready' || !topics.length
              ? 'Loading sections and source...'
              : waiting
                ? 'Searching source...'
                : query.trim()
                  ? results.length + (results.length === 1 ? ' result' : ' results')
                  : 'Guide, playground, and ' + catalog.modules + ' Lean files'}
        </div>
        <div className="results" aria-busy={waiting && status !== 'failed'}>
          <span className="sr" aria-live="polite">
            {matches[active]?.title}
          </span>
          <nav id="search-items" aria-label="Results">
            {matches.map((e, i) => (
              <Link
                key={e.path}
                id={'option-' + i}
                aria-current={i === active ? 'true' : undefined}
                onFocus={() => select(i)}
                onClick={() => dialog.current?.close()}
                to={e.path}
              >
                <small>{e.group}</small>
                <strong>{highlight(e.title, query)}</strong>
                <span>{highlight(e.summary, query)}</span>
              </Link>
            ))}
          </nav>
          {matches.length < results.length && (
            <button className="more" onClick={() => show(limit + 24)}>
              More results <Arrow direction="down" />
            </button>
          )}
          {!matches.length && !waiting && status === 'ready' && topics.length > 0 && (
            <p>
              No matches. Try <code>packing</code> or <code>deploy_calls_sound</code>.
            </p>
          )}
        </div>
        <div className="search-hint">
          Use the arrow keys to move, Enter to open, and Esc to close.
        </div>
      </dialog>
    </>
  );
}
