import {
  EditorView,
  ViewPlugin,
  showTooltip,
  type Tooltip,
  type ViewUpdate,
} from '@codemirror/view';
import { watchHints } from './setup';
import { tokens } from './syntax';
import { sourcePath } from './catalog';
import catalog from './generated/hovers.json';
import type { Point } from './checker';
import { Facet, StateEffect, StateField, type Text } from '@codemirror/state';

const definitions = Facet.define<(view: EditorView, pos: number) => boolean>();
export function goToDefinition(view: EditorView) {
  return view.state.facet(definitions).some((open) => open(view, view.state.selection.main.head));
}

type Hint = [number, number, number, string, [string, number] | null];
type Destination = string | (() => void);
type Hit = { from: number; to: number; text: string; go?: Destination | undefined };
const aliases: Record<string, string> = catalog.aliases;
const files: Record<string, string> = catalog.files;
const lookup = new Map<string, Promise<Hint[]>>();
// Preserve Lean's ordering for overlapping spans on the same line.
const lines = new WeakMap<Hint[], Map<number, Hint[]>>();
function onLine(data: Hint[], line: number) {
  let index = lines.get(data);
  if (!index) {
    index = new Map();
    for (const hint of data) {
      const row = index.get(hint[0]);
      if (row) row.push(hint);
      else index.set(hint[0], [hint]);
    }
    lines.set(data, index);
  }
  return index.get(line);
}
function load(url: string) {
  const pending = lookup.get(url);
  if (pending) return pending;
  const next = fetch(url)
    .then(async (response) => {
      if (!response.ok) throw new Error('Hover data unavailable.');
      return (await response.json()) as Hint[];
    })
    .catch(() => {
      lookup.delete(url);
      return [];
    });
  lookup.set(url, next);
  return next;
}

// Lean sends Markdown. Render signatures, examples and inline names without
// interpreting arbitrary HTML in documentation or user-written doc comments.
function code(source: string) {
  const node = document.createElement('code');
  let end = 0;
  for (const token of tokens(source)) {
    const span = document.createElement('span');
    span.className = 'lean-' + token.kind;
    span.textContent = source.slice(token.from, token.to);
    node.append(source.slice(end, token.from), span);
    end = token.to;
  }
  node.append(source.slice(end));
  return node;
}

function paragraph(dom: HTMLElement, source: string) {
  const parts = source.split(/^\*{3}$/m);
  for (const part of parts) {
    const text = part.trim();
    if (!text) continue;
    if (/^\*import [^*\n]+\*$/.test(text)) {
      dom.append(code(text.slice(1, -1)));
      continue;
    }
    const block = document.createElement('div');
    let end = 0;
    for (const m of text.matchAll(/\x60([^\x60\n]+)\x60/g)) {
      block.append(text.slice(end, m.index), code(m[1]!));
      end = m.index + m[0].length;
    }
    block.append(text.slice(end));
    dom.append(block);
  }
}

export function note(text: string, go?: Destination) {
  const dom = document.createElement('div');
  dom.className = 'lean-note';
  let end = 0;
  for (const m of text.matchAll(/^\x60{3}(?:lean\d*)?[ \t]*\n([^]*?)^\x60{3}[ \t]*$/gm)) {
    paragraph(dom, text.slice(end, m.index));
    dom.append(code(m[1]!.trimEnd()));
    end = m.index + m[0].length;
  }
  paragraph(dom, text.slice(end));
  if (go) {
    const link = document.createElement(typeof go === 'string' ? 'a' : 'button');
    link.textContent = 'Go to definition';
    if (typeof go === 'string' && link instanceof HTMLAnchorElement) {
      link.href = go;
      link.target = '_blank';
      link.rel = 'noopener';
    } else if (typeof go === 'function') link.addEventListener('click', go);
    // Keep the editor focused until the link receives its click.
    link.addEventListener('mousedown', (event) => event.preventDefault());
    dom.append(link);
  }
  return dom;
}

const show = StateEffect.define<Tooltip | null>();
const card = StateField.define<Tooltip | null>({
  create: () => null,
  update(value, tr) {
    for (const effect of tr.effects) if (effect.is(show)) return effect.value;
    return tr.docChanged || tr.selection || tr.reconfigured ? null : value;
  },
  provide: (field) => showTooltip.from(field),
});

type Pointer = Pick<MouseEvent, 'clientX' | 'clientY'>;
const pointerKey = 'omegyu-hover';

// Some browsers clear :hover without sending a pointer event on reload.
// Consume the last position once, within this tab. Never store draft text.
function takePointer() {
  if (typeof window === 'undefined') return;
  try {
    const raw = sessionStorage.getItem(pointerKey);
    if (!raw) return;
    sessionStorage.removeItem(pointerKey);
    const [navigation] = performance.getEntriesByType('navigation');
    if ((navigation as PerformanceNavigationTiming | undefined)?.type !== 'reload') return;
    const saved = JSON.parse(raw) as Pointer & { path: string; pos: number };
    if (Number.isFinite(saved.clientX) && Number.isFinite(saved.clientY)) return saved;
  } catch {
    // The browser can disable session storage.
  }
}

let restored = takePointer();

function underPointer(view: EditorView, event: Pointer) {
  const pos = view.posAtCoords({ x: event.clientX, y: event.clientY });
  if (pos === null) return null;
  const rect = view.coordsAtPos(pos);
  if (!rect || Math.abs(rect.left - event.clientX) > view.defaultCharacterWidth) return null;
  return event.clientX < rect.left ? Math.max(0, pos - 1) : pos;
}

export function hints(
  name: string,
  original: string,
  point: (doc: Text, pos: number) => Point,
  offset: (doc: Text, at: Point) => number,
  goTo: (line: number) => void,
  live: (doc: Text, pos: number, draft: boolean) => Promise<Hit | undefined>,
) {
  const path = files[name];
  const rows = path ? load(path) : Promise.resolve([]);
  let cachedDoc: Text | undefined;
  let edited = false;
  function changed(doc: Text) {
    if (doc !== cachedDoc) {
      cachedDoc = doc;
      edited = doc.toString().trimEnd() !== original.trimEnd();
    }
    return edited;
  }
  function find(data: Hint[], doc: Text, pos: number): Hit | undefined {
    if (changed(doc)) return;
    const { line, column } = point(doc, pos);
    const hint = onLine(data, line)?.find(([, a, b]) => a <= column && column < b);
    if (!hint) return;
    const [, start, end, text, link] = hint;
    return {
      from: offset(doc, { line, column: start }),
      to: offset(doc, { line, column: end }),
      text,
      go: !link
        ? undefined
        : link[0] === name || aliases[link[0]] === name
          ? () => goTo(link[1])
          : sourcePath(...link),
    };
  }
  let ready: Hint[] = [];
  void rows.then((data) => {
    ready = data;
  });
  function open(editor: EditorView, pos: number) {
    const item = find(ready, editor.state.doc, pos);
    if (!item?.go) return false;
    if (typeof item.go === 'string') window.open(item.go, '_blank', 'noopener');
    else item.go();
    return true;
  }
  // Keyboard, restored pointer and live pointer lookups share a single
  // request. Keep the old card reachable while crossing the gap to a link.
  const controller = ViewPlugin.define((view) => {
    let stopWatching = path && !changed(view.state.doc) ? watchHints(rows) : undefined;
    let ticket = 0;
    let timer: ReturnType<typeof setTimeout>;
    let pending = false;
    let byMouse = true;
    let mouse: Pointer | undefined;
    function cancel() {
      ticket++;
      clearTimeout(timer);
      pending = false;
    }
    function schedule(at: () => number | null, delay = 140) {
      cancel();
      pending = true;
      const current = ticket;
      const { doc } = view.state;
      timer = setTimeout(async () => {
        if (current !== ticket || doc !== view.state.doc) return;
        const pos = at();
        const item =
          pos === null
            ? undefined
            : (find(await rows, doc, pos) ?? (await live(doc, pos, changed(doc))));
        if (current !== ticket || doc !== view.state.doc) return;
        pending = false;
        const tooltip: Tooltip | null = item
          ? {
              pos: item.from,
              end: item.to,
              above: true,
              create: () => ({ dom: note(item.text, item.go) }),
            }
          : null;
        if (tooltip || view.state.field(card)) view.dispatch({ effects: show.of(tooltip) });
      }, delay);
    }
    function hide() {
      if (pending) cancel();
      if (view.state.field(card)) view.dispatch({ effects: show.of(null) });
    }
    function pointer(event: PointerEvent) {
      restored = undefined;
      mouse = undefined;
      if (event.pointerType === 'touch' || !(event.target instanceof Element)) return;
      const inside = view.dom.contains(event.target);
      // Keep the current card reachable while crossing other names. In
      // Vim the pointer can start outside the editor. A pointer that has
      // already left both the editor and its card should close it at once.
      if (!inside && byMouse) return hide();
      if (inside) byMouse = true;
      if (inside && event.target.closest('.lean-note')) return cancel();
      const overCode = view.contentDOM.contains(event.target);
      if (overCode) mouse = { clientX: event.clientX, clientY: event.clientY };
      const openCard = view.state.field(card);
      if (overCode || openCard || pending)
        schedule(() => (overCode ? underPointer(view, event) : null), openCard ? 370 : 140);
    }
    function remember() {
      const visible = view.state.field(card);
      if (!byMouse || !mouse || !visible || !path || changed(view.state.doc)) return;
      const pos = underPointer(view, mouse);
      if (pos === null || pos < visible.pos || pos >= (visible.end ?? visible.pos)) return;
      try {
        sessionStorage.setItem(pointerKey, JSON.stringify({ ...mouse, path, pos }));
      } catch {
        // Hover still works without storage.
      }
    }
    window.addEventListener('pointermove', pointer, { passive: true });
    window.addEventListener('pagehide', remember);
    schedule(() => {
      const token = view.contentDOM.querySelector('.cm-line span[class*="lean-"]:hover');
      if (token) return view.posAtDOM(token);
      if (!restored || restored.path !== path || document.documentElement.matches(':hover'))
        return null;
      const target = document.elementFromPoint(restored.clientX, restored.clientY);
      if (!view.contentDOM.contains(target) || changed(view.state.doc)) return null;
      const saved = restored;
      restored = undefined;
      const pos = underPointer(view, saved);
      if (pos !== saved.pos) return null;
      mouse = saved;
      return pos;
    }, 180);
    return {
      update(change: ViewUpdate) {
        if (!change.docChanged) return;
        cancel();
        if (changed(change.state.doc)) {
          stopWatching?.();
          stopWatching = undefined;
        } else if (path) stopWatching ??= watchHints(rows);
      },
      scroll() {
        if (byMouse && view.state.field(card)) hide();
      },
      keyboard(visible: boolean) {
        byMouse = false;
        schedule(
          () => (visible && view.hasFocus ? view.state.selection.main.head : null),
          visible ? 140 : 0,
        );
      },
      destroy() {
        stopWatching?.();
        cancel();
        window.removeEventListener('pointermove', pointer);
        window.removeEventListener('pagehide', remember);
      },
    };
  });
  return {
    cursor(view: EditorView, visible: boolean) {
      view.plugin(controller)?.keyboard(visible);
    },
    extension: [
      card,
      controller,
      definitions.of(open),
      EditorView.domEventHandlers({
        scroll(event, view) {
          if (event.type === 'scroll') view.plugin(controller)?.scroll();
        },
        mousedown(e, view) {
          if (!(e.ctrlKey || e.metaKey) || e.button !== 0) return false;
          const pos = underPointer(view, e);
          if (pos === null || !open(view, pos)) return false;
          e.preventDefault();
          return true;
        },
        keydown(e, view) {
          if (e.key !== 'F12' || !goToDefinition(view)) return false;
          e.preventDefault();
          return true;
        },
      }),
    ],
  };
}
