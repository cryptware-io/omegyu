import { useEffect, useState, useRef, type ReactNode } from 'react';
import { useLocation, useNavigate } from 'react-router';
import type { Lines } from './lines';
import { Copy } from './copy';

// Key the reader by URL to discard the last file before a new request starts.
export function FileContent({
  url,
  download,
  initial,
  children,
}: {
  url: string;
  download: string;
  initial?: string | undefined;
  children: (text: string) => ReactNode;
}) {
  const [raw, load] = useState(initial);
  const [failed, fail] = useState(false);
  useEffect(() => {
    if (initial !== undefined) return;
    const stop = new AbortController();
    void fetch(url, { signal: stop.signal })
      .then(async (r) => {
        if (!r.ok) throw Error('Missing file');
        const body = await r.text();
        if (!stop.signal.aborted) load(body);
      })
      .catch(() => {
        if (!stop.signal.aborted) fail(true);
      });
    return () => stop.abort();
  }, [url, initial]);
  if (failed)
    return (
      <p role="alert">
        Unable to read the file.{' '}
        <a href={url} download={download}>
          Download original
        </a>
      </p>
    );
  if (raw === undefined) return <output>Loading file...</output>;
  return children(raw);
}

type FileView = { select: (span: Lines | undefined, reveal: boolean) => void };
export type LineControls = {
  mount: (view: FileView | null) => void;
  pick: (line: number, extend: boolean) => void;
  clear: () => void;
  goTo: (line: number) => void;
};

function lines(value: string, count: number): Lines | undefined {
  const match = /^#?L?(\d+)(?:-L?(\d+))?$/i.exec(value.trim());
  if (!match) return;
  const a = Number(match[1]),
    b = Number(match[2] ?? a);
  if (Math.min(a, b) < 1 || Math.max(a, b) > count) return;
  return { from: Math.min(a, b), to: Math.max(a, b) };
}

function useFileLines(text: string, path: (from?: number, to?: number) => string) {
  const ref = useRef<FileView | null>(null);
  const anchor = useRef(0);
  const clicked = useRef('');
  const navigate = useNavigate();
  const { hash } = useLocation();
  const count = text.split('\n').length;
  const range = lines(hash, count);
  const [invalid, set] = useState(false);

  function choose(start: number, end: number, manual: boolean) {
    const url = path(Math.min(start, end), Math.max(start, end));
    const location = url.slice(url.indexOf('#'));
    clicked.current = manual ? location : '';
    if (window.location.hash === location) {
      clicked.current = '';
      if (!manual) ref.current?.select(lines(location, count), true);
      return;
    }
    void navigate(url, { replace: true, preventScrollReset: true });
  }
  useEffect(() => {
    const span = lines(hash, count);
    const reveal = clicked.current !== hash;
    if (reveal) anchor.current = span?.from ?? 0;
    ref.current?.select(span, reveal);
    clicked.current = '';
  }, [hash, count, anchor, clicked, ref]);

  const controls: LineControls = {
    mount(view) {
      ref.current = view;
      if (!view) return;
      const initial = lines(window.location.hash, count);
      anchor.current = initial?.from ?? 0;
      if (initial) window.focus();
      view.select(initial, true);
    },
    pick(n, extend) {
      if (!extend || !anchor.current) anchor.current = n;
      choose(anchor.current, n, true);
    },
    clear() {
      if (!hash) return;
      anchor.current = 0;
      void navigate(path(), { replace: true, preventScrollReset: true });
    },
    goTo(n) {
      choose(n, n, false);
    },
  };

  return { choose, controls, hash, count, range, invalid, set };
}

export function FileReader({
  text,
  path,
  actions,
  children,
}: {
  text: string;
  path: (from?: number, to?: number) => string;
  actions: ReactNode;
  children: (controls: LineControls) => ReactNode;
}) {
  const { choose, controls, hash, count, range, invalid, set } = useFileLines(text, path);
  return (
    <>
      <div className="file-actions">
        <form
          onSubmit={(event) => {
            event.preventDefault();
            const requested = lines(String(new FormData(event.currentTarget).get('lines')), count);
            set(!requested);
            if (requested) choose(requested.from, requested.to, false);
          }}
        >
          <label>
            Lines{' '}
            <input
              key={hash}
              aria-label="Line or range"
              placeholder="12-28"
              name="lines"
              aria-invalid={invalid}
              defaultValue={
                range
                  ? range.from === range.to
                    ? String(range.from)
                    : range.from + '-' + range.to
                  : ''
              }
            />
          </label>
          <button>Go</button>
        </form>
        <span>{count.toLocaleString('en-US')} lines</span>
        <Copy
          value={
            typeof window === 'undefined'
              ? ''
              : new URL(path(range?.from, range?.to), window.location.href).href
          }
          label="Copy link"
        />

        {actions}
      </div>
      {invalid && <p role="alert">Enter a line or range from 1 to {count}.</p>}
      {children(controls)}
      <p className="source-note">
        Select a line number. Shift-click another line number to extend the selection.
      </p>
    </>
  );
}
