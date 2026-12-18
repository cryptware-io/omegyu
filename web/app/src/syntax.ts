// Use the same lexical colors before hydration and in CodeMirror. Skip
// nested comments and escaped strings before recognizing identifiers.
const token =
  /--[^\n]*|\/-|"(?:\\.|[^"\\])*"?|#[\w]+|[\p{L}_][\p{L}\p{N}_'!?]*|0x[\da-fA-F]+|\d+|:=|<-|->|=>|[\u2190\u2192\u2254\u27e8\u27e9]/gu;
const keywords = new Set(
  'import open namespace end structure def let theorem by do deriving if then else match with fun return inductive abbrev private protected opaque where variable section class instance extends mutual noncomputable example universe syntax macro infix prefix notation for in partial unsafe export have show from as at termination_by decreasing_by := <- -> => \u2190 \u2192 \u2254'.split(
    ' ',
  ),
);
const tactic = new Set(
  'rfl exact simp intro cases split obtain rw apply decide omega constructor induction next refine change calc unfold'.split(
    ' ',
  ),
);

export function* tokens(source: string) {
  const pattern = new RegExp(token);
  for (let m = pattern.exec(source); m; m = pattern.exec(source)) {
    const word = m[0];
    let kind: string;
    if (word === '/-') {
      let depth = 1;
      const end = /\/-|-\//g;
      end.lastIndex = pattern.lastIndex;
      while (depth && end.exec(source)) depth += source[end.lastIndex - 1] === '/' ? -1 : 1;
      pattern.lastIndex = depth ? source.length : end.lastIndex;
      kind = 'comment';
    } else if (word.startsWith('--')) kind = 'comment';
    else if (keywords.has(word) || word.startsWith('#')) kind = 'kw';
    else if (tactic.has(word)) kind = 'tactic';
    else if (/^["0-9]/.test(word)) kind = 'lit';
    else if (/^[A-Z]/.test(word)) kind = 'type';
    else kind = 'identifier';
    yield { from: m.index, to: pattern.lastIndex, kind };
  }
}
