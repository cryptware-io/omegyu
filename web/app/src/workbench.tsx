import { useState, useEffect, useCallback, useRef, useEffectEvent, type ReactNode } from 'react';
import type { LineControls } from './file-reader';
import type { Language } from './file-syntax';
import type { mountEditor } from './editor';
import { check, type Report, type Point, type GoalsAt } from './checker';
import { BuildOutput, entries, usePublication, type Build } from './artifact';
import { Copy } from './copy';
import { Highlighted, Snippet } from './snippet';

import { useVim, VimToggle, vimEnabled, loadVim } from './vim';

type Editor = ReturnType<typeof mountEditor>;
export type Tools = {
  vim?: boolean | undefined;
  check?: boolean | undefined;
  build?: boolean | undefined;
};
type Props = Tools & {
  library?: LineControls;
  standalone?: Language;
  name: string;
  original: string;
  excerpt?: string;
  selector?: ReactNode;
  renderAside?: (build: Build | undefined, draft: boolean) => ReactNode;
};
const strokes = {
  check: 'm3 10 4.5 4.5L17 5',
  build: 'm2 6 8-4 8 4-8 4zM2 10l8 4 8-4M2 14l8 4 8-4',
  reset: 'M3 4v5h5M3 9a7 7 0 1 1 2 6',
};
function CommandIcon({ action }: { action: keyof typeof strokes }) {
  return (
    <svg
      width="16"
      height="16"
      viewBox="0 0 20 20"
      aria-hidden="true"
      fill="none"
      stroke="currentColor"
      strokeWidth="1.7"
      strokeLinecap="round"
      strokeLinejoin="round"
    >
      <path d={strokes[action]} />
    </svg>
  );
}

function Verdict({ ok }: { ok: boolean }) {
  return (
    <svg className="verdict" viewBox="0 0 20 20" fill="none" aria-hidden="true">
      <circle cx="10" cy="10" r="9" fill="currentColor" />
      <path
        d={ok ? 'M5.5 10 8.5 13.1 14.6 6.8' : 'M6.5 6.5L13.5 13.5M13.5 6.5L6.5 13.5'}
        stroke="white"
        strokeWidth="1.8"
        strokeLinecap="round"
        strokeLinejoin="round"
      />
    </svg>
  );
}

function Diagnostics({
  message,
  report,
  cancel,
  jump,
  inline,
}: {
  message: string;
  report: Report | undefined;
  cancel: () => void;
  jump: (point: Point) => void;
  inline: boolean;
}) {
  if (inline && !message && !report) return null;
  return (
    <section className="diagnostics" aria-live="polite">
      {!inline && <div className="status-label">Lean diagnostics</div>}
      <h2 className={report?.ok ? 'succeeded' : report ? 'failed' : ''}>
        {!message && report && <Verdict ok={report.ok} />}
        {message ||
          (report
            ? report.ok
              ? report.artifact
                ? 'Build complete'
                : 'File accepted'
              : 'Check failed'
            : 'Ready to check')}
      </h2>
      {message ? (
        <button className="secondary" onClick={cancel}>
          Cancel check
        </button>
      ) : report ? (
        <>
          {report.ok && !inline && (
            <p>
              {report.artifact
                ? 'Inspect the bytecode and ABI below the editor.'
                : 'Lean checked the full file. Move the cursor into a proof to see the goal at that step.'}
            </p>
          )}
          {report.failure && <pre>{report.failure}</pre>}
          {!!report.diagnostics.length && (
            <pre>
              {report.diagnostics.map(({ data, pos }, i) => (
                <span key={i}>
                  {pos && (
                    <button onClick={() => jump(pos)}>
                      Line {pos.line}, column {pos.column + 1}
                    </button>
                  )}
                  {'\n' + data + '\n'}
                </span>
              ))}
            </pre>
          )}
        </>
      ) : (
        <p>
          Hover over a name to see its type. Press <kbd>Ctrl+Space</kbd> for completions. To check
          the file, press <kbd>Ctrl+Enter</kbd> or <kbd>Cmd+Enter</kbd> on macOS.
        </p>
      )}
    </section>
  );
}

const precedes = (a: Point, b: Point) =>
  a.line < b.line || (a.line === b.line && a.column <= b.column);

function Goals({ value, report }: { value: GoalsAt; report: Report | undefined }) {
  const { point, goals, kind } = value;
  const proved = report?.completed?.some(
    ({ pos, endPos }) => precedes(pos, point) && precedes(point, endPos),
  );
  const title =
    kind === 'term' ? 'Expected type' : goals.length === 1 ? 'Goal at cursor' : 'Goals at cursor';
  return (
    <div className="proof-goals">
      <div className="point-heading">
        <strong>{title}</strong>
        <span>
          Line {point.line}, column {point.column + 1}
        </span>
        {proved && (
          <span className="proof-ok">
            <Verdict ok={true} />
            Proof complete
          </span>
        )}
      </div>
      {goals.length === 0 && <p>No goals left at this step.</p>}
      {goals.map(({ name, hyps, target }, i) => (
        <div className="lean-goal" key={i}>
          {name && <span className="case-name">{name}</span>}
          {hyps.map((h, j) => (
            <div className="hypothesis" key={j}>
              <b>{h.names.join(' ')}</b>
              {' : '}
              <Highlighted language="lean" text={h.type + (h.value ? ' := ' + h.value : '')} />
            </div>
          ))}
          <div className="target">
            {kind === 'tactic' && <span aria-label="Goal">|- </span>}
            <Highlighted language="lean" text={target} />
          </div>
        </div>
      ))}
    </div>
  );
}

export function Workbench({
  name,
  original,
  excerpt,
  selector,
  renderAside,
  library,
  standalone,
  vim: allowVim = true,
  check: allowCheck = !standalone,
  build: allowBuild = !standalone,
}: Props) {
  const inline = excerpt !== undefined;
  const inLibrary = !!library;
  const key = 'omegyu.lean.1.' + name;
  const slice = excerpt ?? original;
  const start = original.indexOf(slice);
  const before = original.slice(0, start);
  const after = original.slice(start + slice.length);
  const partial = inline && original.trim() !== slice.trim();
  const first = before.split('\n').length;
  const [expanded, expand] = useState(false);
  const [editing, setEditing] = useState(!inline);
  const editable = useRef(!inline);
  const vim = useVim() && allowVim;
  const [mode, setMode] = useState('normal');
  const [source, edit] = useState(original);
  const [ready, enable] = useState(false);
  const [revision, bump] = useState(0);
  const [report, show] = useState<Report>();
  const [goals, setGoals] = useState<GoalsAt | null>(null);
  const details = useRef<HTMLDivElement>(null);
  const displayGoals = useEffectEvent((value: GoalsAt | null) => {
    const element = details.current;
    if (element) {
      // At the end of the page, removing a tall goal can force the browser
      // to clamp scrollY. Keep only the space needed to hold the viewport.
      const room = document.documentElement.scrollHeight - innerHeight - window.scrollY;
      const reserve = Math.max(0, element.getBoundingClientRect().height - Math.max(0, room));
      element.style.minHeight = reserve + 'px';
    }
    setGoals(value);
  });
  const [message, status] = useState('');
  const [resetting, ask] = useState(false);
  const [storage, persist] = useState(true);
  const options = allowBuild ? entries(name) : [];
  const initial = options.at(-1) ?? '';
  const [declaration, setName] = useState(initial);
  const [config, configure] = useState(!!initial);
  const editor = useRef<Editor | null>(null);
  const clear = useEffectEvent(() => library?.clear());
  const attach = useEffectEvent((view: Editor | null) => library?.mount(view));
  const pick = useEffectEvent((line: number, extend: boolean) => library?.pick(line, extend));
  const goTo = useEffectEvent((line: number) => {
    if (library) library.goTo(line);
    else jump({ line, column: 0 });
  });
  const host = useRef<HTMLDivElement>(null);
  const running = useRef<AbortController | null>(null);
  const changed = useRef(0);
  const pending = useRef<Point | null>(null);
  const draft = useRef(original);
  const marks = useRef<Report | undefined>(undefined);
  const pristine = source === original;
  const publishedName = pristine && options.includes(declaration) ? declaration : undefined;
  const publication = usePublication(publishedName);
  const built = report?.artifact ?? publication;
  const prefix = expanded ? '' : before;
  const suffix = expanded ? '' : after;
  const visible = source.slice(prefix.length, source.length - suffix.length);
  const fail = useCallback((error: unknown) => {
    show({
      ok: false,
      diagnostics: [],
      failure: error instanceof Error ? error.message : String(error),
    });
  }, []);
  async function run(target?: string) {
    if (running.current) return;
    const version = changed.current;
    const controller = (running.current = new AbortController());
    show(undefined);
    marks.current = undefined;
    setGoals(null);
    try {
      const result = await check({ name, source }, status, controller.signal, target);
      if (changed.current === version && !controller.signal.aborted) {
        marks.current = result;
        show(result);
        editor.current?.show(result.diagnostics);
      }
    } catch (error) {
      if (version === changed.current && !controller.signal.aborted) fail(error);
    } finally {
      if (running.current === controller) {
        running.current = null;
        status('');
      }
    }
  }
  useEffect(() => {
    let live = true;
    async function mount() {
      const [{ mountEditor }] = await Promise.all([
        import('./editor'),
        allowVim && vimEnabled() && loadVim().catch(fail),
      ]);
      if (!live || !host.current) return;
      if (!inline && !revision) {
        try {
          draft.current = localStorage.getItem(key) ?? original;
        } catch {
          persist(false);
        }
      }
      const text = draft.current;
      edit(text);
      editor.current = mountEditor(host.current, {
        name,
        prefix,
        suffix,
        editable: editable.current,
        vim: allowVim,
        standalone,
        goTo: (line) => goTo(line),
        clear: () => clear(),
        pick: inLibrary ? (line, extend) => pick(line, extend) : undefined,
        original: original.slice(prefix.length, original.length - suffix.length),
        value: text.slice(prefix.length, text.length - suffix.length),
        line: expanded ? first : 1,
        goals: (value) => displayGoals(value),
        mode: setMode,
        error: fail,
        changed(next) {
          changed.current++;
          setGoals(null);
          draft.current = next;
          edit(next);
          show(undefined);
          marks.current = undefined;
          ask(false);
          if (!inline) {
            try {
              localStorage.setItem(key, next);
            } catch {
              persist(false);
            }
          }
        },
      });
      attach(editor.current);
      enable(true);
      if (marks.current) editor.current.show(marks.current.diagnostics);
      if (pending.current) editor.current.jump(pending.current);
      pending.current = null;
    }
    void mount().catch(fail);
    return () => {
      live = false;
      attach(null);
      editor.current?.destroy();
      editor.current = null;
    };
  }, [
    revision,
    standalone,
    allowVim,
    name,
    key,
    inline,
    inLibrary,
    first,
    expanded,
    prefix,
    suffix,
    original,
    fail,
    draft,
    editable,
    editor,
    host,
    marks,
    pending,
  ]);
  useEffect(
    () => () => {
      running.current?.abort();
      running.current = null;
    },
    [],
  );
  function reset() {
    if (!inline)
      try {
        localStorage.removeItem(key);
      } catch {
        persist(false);
      }
    editable.current = !inline;
    setEditing(!inline);
    draft.current = original;
    edit(original);
    show(undefined);
    marks.current = undefined;
    setGoals(null);
    ask(false);
    setName(initial);
    configure(!!initial);
    expand(false);
    bump(revision + 1);
  }
  function jump(at: Point) {
    if (
      partial &&
      !expanded &&
      (at.line < first || at.line >= first + visible.split('\n').length)
    ) {
      pending.current = at;
      expand(true);
    } else editor.current?.jump(at);
  }
  const toggle = allowVim && (
    <VimToggle ready={ready} on={vim} mode={mode} focus={() => editor.current?.focus()} />
  );
  const commands = (
    <>
      {allowCheck && (
        <button
          className="primary"
          aria-keyshortcuts="Control+Enter Meta+Enter"
          disabled={!ready || !!message}
          onClick={() => run()}
        >
          {!inline && <CommandIcon action="check" />}Check
        </button>
      )}
      {allowBuild && (!inline || initial || inLibrary) && (
        <button
          className="compile"
          disabled={!ready || !!message || (config && !declaration.trim())}
          onClick={() => (config ? run(declaration.trim()) : configure(true))}
        >
          {!inline && <CommandIcon action="build" />}
          {config ? 'Build' : 'Build...'}
        </button>
      )}
      <button
        className="reset"
        disabled={
          !ready || !!message || (!inline && pristine && !report && declaration === initial)
        }
        onClick={() => {
          if (!inline) return ask(true);
          if (editing || vim) return reset();
          editable.current = true;
          setEditing(true);
          editor.current?.edit();
        }}
      >
        {!inline && <CommandIcon action="reset" />}
        {inline ? (editing || vim ? 'Rewind' : 'Edit') : 'Reset'}
      </button>
    </>
  );
  const diagnostics = (
    <Diagnostics
      message={message}
      report={report}
      cancel={() => running.current?.abort()}
      jump={jump}
      inline={inline}
    />
  );
  const rows = (expanded ? original : slice).split('\n').length;
  return (
    <>
      <div
        data-editor="workbench"
        data-file={standalone ? name : name + '.lean'}
        data-language={standalone ?? 'lean'}
        className={'workspace ' + (inline ? 'inline-editor' : 'playground')}
        onKeyDownCapture={(e) => {
          if (allowCheck && (e.ctrlKey || e.metaKey) && e.key === 'Enter') {
            e.preventDefault();
            e.stopPropagation();
            void run();
          }
        }}
      >
        <div className="panes">
          <div className="buffer">
            {!inline && (
              <div className="toolbar">
                {selector}
                {commands}
              </div>
            )}
            {(!inline || (inLibrary && !initial)) && config && (
              <label className="declaration">
                Contract
                <input
                  aria-label="Contract declaration"
                  placeholder="Counter.contract"
                  value={declaration}
                  disabled={!!message}
                  onChange={(e) => {
                    setName(e.target.value);
                    show(undefined);
                  }}
                />
              </label>
            )}
            {resetting && (
              <div className="reset-bar">
                Discard changes to this file?
                <button onClick={reset}>Discard</button>
                <button onClick={() => ask(false)}>Cancel</button>
              </div>
            )}
            {inline && !inLibrary ? (
              <Snippet
                layout="inline"
                name={
                  (standalone ? name : name + '.lean') +
                  (partial && !expanded
                    ? ' / Lines ' + first + '-' + (first + visible.split('\n').length - 1)
                    : '')
                }
                text={visible}
                rows={rows}
                host={host}
                ready={ready}
                actions={
                  <>
                    {partial && (
                      <button
                        aria-expanded={expanded}
                        disabled={
                          !!message ||
                          (expanded && (!source.startsWith(before) || !source.endsWith(after)))
                        }
                        onClick={() => expand(!expanded)}
                      >
                        {expanded ? 'Show excerpt' : 'Full file'}
                      </button>
                    )}
                    {!standalone && (
                      <a href={'/sources/' + name + '.lean'} download>
                        Download
                      </a>
                    )}
                  </>
                }
              />
            ) : (
              <Snippet
                layout={inLibrary ? 'library' : 'playground'}
                host={host}
                fallback={ready ? '' : visible}
              />
            )}
            {inline ? (
              <div className="toolbar">
                {commands}
                {toggle}
                {options.length > 1 && (
                  <select
                    value={declaration}
                    aria-label="Contract declaration"
                    onChange={(e) => {
                      setName(e.target.value);
                      show(undefined);
                    }}
                    disabled={!!message}
                  >
                    {options.map((s) => (
                      <option key={s} value={s}>
                        {s}
                      </option>
                    ))}
                  </select>
                )}
              </div>
            ) : (
              <div className="meta">
                <span>{name}.lean</span>
                <span>
                  {!storage
                    ? 'Local storage unavailable'
                    : pristine
                      ? 'Published source'
                      : 'Draft saved locally'}
                </span>
                {toggle}
                <Copy value={source} label="Copy file" />
              </div>
            )}
          </div>
          {inline ? (
            diagnostics
          ) : (
            <aside>
              {diagnostics}
              {renderAside?.(ready && built ? built : undefined, !!report?.artifact)}
            </aside>
          )}
        </div>
        {report && !report.artifact && (
          <div ref={details} className="cursor-info">
            {goals && <Goals value={goals} report={report} />}
          </div>
        )}
      </div>
      <BuildOutput built={built} draft={!!report?.artifact} publication={publishedName} />
    </>
  );
}
