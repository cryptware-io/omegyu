import { tokens } from './syntax';

// This is a display lexer. Recognition never determines which code gets built.
type Token = { from: number; to: number; kind: string };
const words = (s: string) => new Set(s.split(' '));
const keyword = words(
  'pragma solidity import as from abstract contract interface library is override virtual constant immutable public private internal external view pure payable nonpayable indexed returns storage memory calldata function modifier constructor event error struct enum mapping using for type if else while do try catch return break continue emit revert new throw delete fallback receive unchecked assembly let switch case default leave anonymous transient global',
);
const builtin = words(
  'abi msg block tx super this assert require keccak256 sha256 ripemd160 ecrecover now gasleft selfdestruct addmod mulmod blockhash address payable',
);
const solidity =
  /\/\/[^\n]*|\/\*[\s\S]*?(?:\*\/|$)|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|0x[\da-fA-F_]+|\d[\d_]*(?:\.\d+)?|[a-zA-Z_$][\w$]*|=>|:=/g;
const json = /"(?:\\.|[^"\\])*"|true|false|null|-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?/g;
const ir = /0x[\da-fA-F]+|#\d+|\d+|[a-zA-Z_][\w.]*|[()[\]]/g;
const shell =
  /(?<!\S)#[^\n]*|"(?:\\.|[^"\\])*"|'[^']*'|\$[\w@]+|(?<!\S)--?[a-z][\w-]*|(?<!\S)[A-Za-z_]\w*(?==)|&&|\|/g;
const toml = /#[^\n]*|"(?:\\.|[^"\\])*"|\[+[^\]\n]+\]+|[\w-]+(?=\s*=)|\b(?:true|false|\d+)\b/g;

export type Language = 'lean' | 'solidity' | 'json' | 'ir' | 'shell' | 'toml' | 'text';

export function fileLanguage(name: string): Language {
  if (name.endsWith('.lean')) return 'lean';
  if (name.endsWith('.sol')) return 'solidity';
  if (name.endsWith('.json')) return 'json';
  if (name.endsWith('.toml')) return 'toml';
  return name === 'imports.txt' ? 'text' : 'ir';
}

export function tokenClass(language: Language, kind: string) {
  return (language === 'lean' ? 'lean-' : 'file-') + kind;
}

export function* fileTokens(language: Language, text: string): Generator<Token> {
  if (language === 'lean') {
    yield* tokens(text);
    return;
  }
  if (language === 'text') return;
  if (language === 'shell' || language === 'toml') {
    for (const { 0: word, index: from } of text.matchAll(language === 'shell' ? shell : toml)) {
      let kind = 'key';
      if (word.startsWith('#')) kind = 'comment';
      else if (/^['"\d]/.test(word) || word === 'true' || word === 'false') kind = 'lit';
      else if (/^[-[&|]/.test(word)) kind = 'kw';
      yield { from, to: from + word.length, kind };
    }
    return;
  }
  const sol = language === 'solidity';
  const data = language === 'json';
  const pattern = sol ? solidity : data ? json : ir;
  let key = '';
  for (const m of text.matchAll(pattern)) {
    const w = m[0];
    const from = m.index,
      to = from + w.length;
    let kind: string;
    if (sol) {
      if (w.startsWith('/')) kind = 'comment';
      else if (keyword.has(w) || w === '=>' || w === ':=') kind = 'kw';
      else if (/^(?:u?int\d*|bytes\d*|string|bool|address)$/.test(w) || /^[A-Z]/.test(w))
        kind = 'type';
      else if (/^['"\d]/.test(w) || w === 'true' || w === 'false') kind = 'lit';
      else if (builtin.has(w)) kind = 'builtin';
      else if (/^\s*\(/.test(text.slice(to, to + 32))) kind = 'function';
      else continue;
    } else if (data) {
      if (w.startsWith('"') && text[to] === ':') {
        key = w.slice(1, -1);
        kind = 'key';
      } else if (key === 'op' && w.startsWith('"')) kind = 'op';
      else if (w.startsWith('"0x') || key === 'bytes') kind = 'hex';
      else if (/^"-?[0-9]+"$/.test(w) || !w.startsWith('"')) kind = 'number';
      else kind = 'lit';
    } else {
      const dot = w.lastIndexOf('.');
      if (dot !== -1) {
        const base = w.slice(0, dot);
        yield { from, to: from + dot + 1, kind: 'qualifier' };
        kind =
          base.endsWith('Op') || base.endsWith('Code')
            ? 'op'
            : base.endsWith('Instr')
              ? 'kw'
              : base.endsWith('Expr')
                ? 'type'
                : 'function';
        yield { from: from + dot + 1, to, kind };
        continue;
      }
      if (w.startsWith('0x')) {
        const padding = /^0x0+(?=[0-9a-f])/i.exec(w)?.[0].length ?? 0;
        if (padding) yield { from, to: from + padding, kind: 'padding' };
        yield { from: from + padding, to, kind: 'hex' };
        continue;
      }
      kind = w.startsWith('#') ? 'type' : /^\d/.test(w) ? 'number' : 'qualifier';
    }
    yield { from, to, kind };
  }
}

// Changing the spelling never changes line numbers. Keep the word width.
export function compactWords(text: string) {
  return text
    .replace(/\bOmegyu\.(?:Ir\.|Evm\.)?/g, '')
    .replace(/\b0x0+(?=[0-9a-f]+#256\b)/gi, '0x');
}

const transactions: Record<string, string> = {
  creation: 'Creation',
  first: 'First increment',
  again: 'Next increment',
  read: 'Getter',
  quotes: 'DoubleHash quotes',
};

// These two JSON products are compacted by the Lean driver. Render each
// instruction and quote on one line. Preserve the original download.
export function displayFile(name: string, raw: string) {
  let text = raw.trimEnd();
  if (name === 'Counter.json' || name === 'Trace.json') {
    text = JSON.stringify(JSON.parse(raw), null, 2);
    if (name === 'Trace.json')
      text = text.replace(/\{\n(?: +"\w+": (?:\d+|"[\w]*"),?\n){3,6} +\}/g, (s) =>
        s.replace(/\n +/g, ' '),
      );
  }
  const jumps: { line: number; label: string }[] = [];
  const steps: Record<string, number[]> = {};
  let current: string | undefined;
  for (const [i, line] of text.split('\n').entries()) {
    let label: string | undefined;
    if (name.endsWith('.sol')) {
      label = /^\s*(?:function\s+([$\w]+)|(constructor|fallback|receive))\s*\(/
        .exec(line)
        ?.slice(1)
        .find(Boolean);
    } else if (name.endsWith('.json')) {
      const key = /^  "([^"]+)":/.exec(line)?.[1];
      if (key) {
        current = key;
        label = name === 'Trace.json' ? transactions[key] : key;
      }
      if (name === 'Trace.json' && current && line.includes('"op":'))
        (steps[current] ??= []).push(i + 1);
    } else if (name !== 'imports.txt') {
      label = /\.(sstore|sload|revert|mstore|return_|return|stop|add|xor)\b/
        .exec(line)?.[1]
        ?.toUpperCase();
    }
    if (label) jumps.push({ line: i + 1, label });
  }
  return { text, jumps, steps };
}
