import { EditorState, StateField, type Extension, type Text } from '@codemirror/state';
import { Decoration, EditorView, lineNumbers } from '@codemirror/view';
import { fileTokens, tokenClass, type Language } from './file-syntax';

export function access(label: string, editable: boolean) {
  return [
    EditorState.readOnly.of(!editable),
    EditorView.editable.of(editable),
    EditorView.contentAttributes.of({
      'aria-label': label,
      spellcheck: 'false',
      role: 'textbox',
      'aria-readonly': String(!editable),
      tabindex: '0',
    }),
  ];
}

type Options = {
  parent: HTMLElement;
  doc: string | Text;
  language: Language;
  anchor?: number;
  gutter?: Extension;
  extensions?: Extension;
} & ({ readOnly: true; name: string } | { readOnly: false; mode: Extension });

// Only an interactive editor can supply a reconfigurable editing mode.
export function codeView(options: Options) {
  const { parent, doc, language, anchor = 0, gutter = lineNumbers(), extensions = [] } = options;
  const color = (text: string) =>
    Decoration.set(
      Array.from(fileTokens(language, text), ({ from, to, kind }) =>
        Decoration.mark({ class: tokenClass(language, kind) }).range(from, to),
      ),
    );
  const highlight = StateField.define({
    create: (state) => color(state.doc.toString()),
    update: (value, tr) => (tr.docChanged ? color(tr.newDoc.toString()) : value),
    provide: (field) => EditorView.decorations.from(field),
  });
  return new EditorView({
    parent,
    doc,
    selection: { anchor },
    extensions: [
      highlight,
      options.readOnly ? access(options.name, false) : options.mode,
      gutter,
      extensions,
    ],
  });
}

export function mountSnippet(parent: HTMLElement, name: string, doc: string, language: Language) {
  return codeView({
    parent,
    doc,
    name,
    language,
    readOnly: true,
    gutter: language === 'shell' || language === 'ir' ? [] : lineNumbers(),
    extensions: EditorView.lineWrapping,
  });
}
