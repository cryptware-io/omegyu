import { StateEffect, StateField } from '@codemirror/state';
import { Decoration, EditorView, lineNumbers, type DecorationSet } from '@codemirror/view';

export type Lines = { from: number; to: number };
const select = StateEffect.define<Lines | undefined>();
export const selected = StateField.define<DecorationSet>({
  create: () => Decoration.none,
  update(value, tr) {
    for (const effect of tr.effects) {
      if (!effect.is(select)) continue;
      if (!effect.value) return Decoration.none;
      const { from, to } = effect.value;
      const lines = [];
      for (let i = from; i <= Math.min(to, tr.state.doc.lines); i++) {
        const attrs: Record<string, string> = { class: 'line selected-line' };
        if (i === from) attrs['aria-current'] = 'location';
        lines.push(Decoration.line({ attributes: attrs }).range(tr.state.doc.line(i).from));
      }
      return Decoration.set(lines);
    }
    return tr.docChanged ? value.map(tr.changes) : value;
  },
  provide: (f) => EditorView.decorations.from(f),
});

export function selectLines(view: EditorView, range: Lines | undefined, reveal: boolean) {
  view.dispatch({ effects: select.of(range) });
  if (range && reveal) {
    view.focus();
    const pos = view.state.doc.line(Math.min(range.from, view.state.doc.lines)).from;
    view.dispatch({
      selection: { anchor: pos },
      effects: EditorView.scrollIntoView(pos, { y: 'start', yMargin: 38 }),
    });
  }
}

export function numberedLines(
  options: { pick?: ((line: number, extend: boolean) => void) | undefined; clear: () => void },
  first = 1,
) {
  return [
    options.pick
      ? [
          selected,
          EditorView.domEventHandlers({
            mousedown(event) {
              if (event.button === 0 && !event.ctrlKey && !event.metaKey) options.clear();
              return false;
            },
            keydown(event) {
              if (event.key === 'Escape') options.clear();
              return false;
            },
          }),
        ]
      : [],
    lineNumbers({
      formatNumber: (n) => String(n + first - 1),
      domEventHandlers: {
        mousedown(editor, block, event) {
          if (!options.pick || !(event instanceof MouseEvent) || event.button !== 0) return false;
          event.preventDefault();
          options.pick(editor.state.doc.lineAt(block.from).number, event.shiftKey);
          return true;
        },
      },
    }),
  ];
}
