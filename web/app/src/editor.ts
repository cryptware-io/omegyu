import { Compartment, EditorState, StateField, Text } from '@codemirror/state';
import { EditorView, Decoration, keymap, highlightActiveLine } from '@codemirror/view';
import { defaultKeymap, history, historyKeymap, indentWithTab } from '@codemirror/commands';
import { autocompletion, type CompletionContext } from '@codemirror/autocomplete';
import { setDiagnostics, setDiagnosticsEffect } from '@codemirror/lint';
import { complete, info, type GoalsAt, type Diagnostic, type Point } from './checker';
import { hints, note } from './hints';
import { numberedLines, selectLines, type Lines } from './lines';
import { bindings, listenVim, loadVim, vimEnabled } from './vim';
import { tokens } from './syntax';

function color(state: EditorState) {
  return Decoration.set(
    Array.from(tokens(state.doc.toString()), ({ from, to, kind }) =>
      Decoration.mark({ class: 'lean-' + kind }).range(from, to),
    ),
  );
}
export const highlight = StateField.define({
  create: color,
  update: (value, tr) => (tr.docChanged ? color(tr.state) : value),
  provide: (field) => EditorView.decorations.from(field),
});

// Lean counts Unicode scalars, CodeMirror counts UTF-16 code units.
export function point(doc: Text, pos: number): Point {
  const line = doc.lineAt(pos);
  return { line: line.number, column: Array.from(line.text.slice(0, pos - line.from)).length };
}
export function offset(doc: Text, at: Point) {
  if (at.line > doc.lines) return doc.length;
  const line = doc.line(Math.max(1, at.line));
  return line.from + Array.from(line.text).slice(0, at.column).join('').length;
}

type Options = {
  name: string;
  value: string;
  original: string;
  editable: boolean;
  prefix: string;
  suffix: string;
  line: number;
  pick?: ((line: number, extend: boolean) => void) | undefined;
  clear: () => void;
  goTo: (line: number) => void;
  mode: (name: string) => void;
  changed: (source: string) => void;
  goals: (goals: GoalsAt | null) => void;
  error: (reason: unknown) => void;
};

export function mountEditor(parent: HTMLElement, options: Options) {
  let timer: ReturnType<typeof setTimeout>;
  let active = true;
  const { prefix, suffix } = options;
  const first = prefix.split('\n').length;
  const firstColumn = Array.from(prefix.slice(prefix.lastIndexOf('\n') + 1)).length;
  const position = (doc: Text, pos: number) => {
    const { line, column } = point(doc, pos);
    return { line: line + first - 1, column: column + (line === 1 ? firstColumn : 0) };
  };
  const local = (doc: Text, at: Point) => {
    if (at.line < first) return 0;
    return offset(doc, {
      line: at.line - first + 1,
      column: Math.max(0, at.column - (at.line === first ? firstColumn : 0)),
    });
  };
  const file = (doc: Text) => ({ source: prefix + doc.toString() + suffix, name: options.name });
  function goals(view: EditorView) {
    clearTimeout(timer);
    timer = setTimeout(async () => {
      const { doc, selection } = view.state;
      try {
        const result = await info(file(doc), position(doc, selection.main.head));
        if (active && doc === view.state.doc && selection.eq(view.state.selection))
          options.goals(
            result && (result.goals || result.termGoal)
              ? {
                  kind: result.goals ? 'tactic' : 'term',
                  goals: result.goals ?? [result.termGoal!],
                  point: position(doc, selection.main.head),
                }
              : null,
          );
      } catch (error) {
        if (active) options.error(error);
      }
    }, 170);
  }
  async function suggestions(ctx: CompletionContext) {
    const { doc } = ctx.state;
    const word = ctx.matchBefore(/[\p{L}\p{N}_'!?]+$/u);
    if (!ctx.explicit && !ctx.matchBefore(/\.[\p{L}\p{N}_'!?]*$/u)) return null;
    try {
      const items = await complete(file(doc), position(doc, ctx.pos), () => ctx.aborted || !active);
      if (!items?.length || ctx.aborted) return null;
      return {
        from: word?.from ?? ctx.pos,
        validFor: /^[\p{L}\p{N}_'!?]*$/u,
        options: items.map(({ label, describe, deprecated }) => ({
          label,
          boost: deprecated ? -90 : 0,
          info: async () => {
            const detail = await describe().catch(() => undefined);
            return detail
              ? note(
                  [
                    detail.detail && '\x60\x60\x60lean\n' + detail.detail + '\n\x60\x60\x60',
                    detail.documentation,
                  ]
                    .filter(Boolean)
                    .join('\n\n'),
                )
              : null;
          },
        })),
      };
    } catch (error) {
      if (active && !ctx.aborted) options.error(error);
      return null;
    }
  }
  const initial = Text.of(options.value.split('\n'));
  const start = initial.line(Math.min(initial.lines, options.line)).from;
  const mode = new Compartment();
  let enabled = options.editable;
  let useVim = !!bindings && vimEnabled();
  let normal = useVim;
  const hover = hints(
    options.name,
    options.original,
    position,
    local,
    options.goTo,
    async (doc, pos, draft) => {
      try {
        const item = (
          await info(
            file(doc),
            position(doc, pos),
            draft ? () => !active || doc !== view.state.doc : undefined,
          )
        )?.hover;
        if (item && active)
          return { from: local(doc, item.pos), to: local(doc, item.endPos), text: item.text };
      } catch (error) {
        if (active) options.error(error);
      }
    },
  );
  function cursorHint(editor: EditorView) {
    hover.cursor(editor, normal && editor.hasFocus);
  }
  function editing() {
    const yes = enabled || useVim;
    return [
      useVim ? bindings!.vim() : [],
      EditorState.readOnly.of(!yes),
      EditorView.editable.of(yes),
      EditorView.contentAttributes.of({
        'aria-label': 'Program',
        spellcheck: 'false',
        role: 'textbox',
        'aria-readonly': String(!yes),
        tabindex: '0',
      }),
      ...(yes ? [autocompletion({ override: [suggestions], activateOnTypingDelay: 420 })] : []),
    ];
  }
  const view: EditorView = new EditorView({
    parent,
    doc: initial,
    selection: { anchor: start },
    extensions: [
      highlight,
      mode.of(editing()),
      numberedLines(options, first),
      EditorState.transactionExtender.of((tr) =>
        tr.docChanged ? { effects: setDiagnosticsEffect.of([]) } : null,
      ),
      history(),
      highlightActiveLine(),
      hover.extension,
      keymap.of([indentWithTab, ...defaultKeymap, ...historyKeymap]),
      EditorView.updateListener.of((update) => {
        if (update.docChanged) options.changed(file(update.state.doc).source);
        if (update.selectionSet || update.docChanged) goals(update.view);
        if (useVim && (update.selectionSet || update.docChanged || update.focusChanged))
          cursorHint(update.view);
      }),
    ],
  });
  function reportMode() {
    normal = useVim;
    options.mode('normal');
    bindings?.getCM(view)?.on('vim-mode-change', (event: { mode: string }) => {
      normal = event.mode === 'normal';
      options.mode(event.mode);
      cursorHint(view);
    });
  }
  reportMode();
  function applyVim() {
    if (!active || useVim === vimEnabled()) return;
    useVim = vimEnabled();
    view.dispatch({ effects: mode.reconfigure(editing()) });
    reportMode();
  }
  function syncVim() {
    if (!vimEnabled() || bindings) return applyVim();
    options.mode('loading');
    void loadVim().then(applyVim, (error) => {
      if (active && vimEnabled()) options.error(error);
    });
  }
  const unsubscribe = listenVim(syncVim);
  syncVim();
  if (start)
    view.dispatch({ effects: EditorView.scrollIntoView(start, { y: 'start', yMargin: 36 }) });
  return {
    select(range: Lines | undefined, reveal: boolean) {
      selectLines(view, range, reveal);
    },
    focus() {
      view.focus();
    },
    edit() {
      enabled = true;
      view.dispatch({ effects: mode.reconfigure(editing()) });
      view.focus();
    },
    show(diagnostics: Diagnostic[]) {
      const doc = view.state.doc;
      view.dispatch(
        setDiagnostics(
          view.state,
          diagnostics.flatMap((item) => {
            if (
              !item.pos ||
              item.pos.line < first ||
              item.pos.line >= first + doc.lines ||
              item.severity === 'information'
            )
              return [];
            const from = local(doc, item.pos);
            const to = Math.min(
              doc.length,
              Math.max(from + 1, item.endPos ? local(doc, item.endPos) : from),
            );
            return [{ from, to, message: item.data, severity: item.severity }];
          }),
        ),
      );
      goals(view);
    },
    jump(at: Point) {
      const pos = local(view.state.doc, at);
      view.dispatch({ selection: { anchor: pos }, scrollIntoView: true });
      view.focus();
    },
    destroy() {
      unsubscribe();
      active = false;
      clearTimeout(timer);
      view.destroy();
    },
  };
}
