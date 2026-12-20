import { readFileSync } from 'node:fs';
import { createElement } from 'react';
import { renderToStaticMarkup } from 'react-dom/server';
import { expect, test } from 'vitest';
import { Code } from '../../src/code';
import { compactWords, displayFile, fileLanguage, fileTokens } from '../../src/file-syntax';
import files from '../../src/generated/files.json';
import benchmark from '../../src/generated/benchmark.json';
import catalog from '../../src/generated/contracts.json';
import { search } from '../../src/search-index';

const values = (s: string) => Array.from(s.matchAll(/0x[0-9a-f]+(?=#256)/gi), (m) => BigInt(m[0]));
const source = (name: string) => readFileSync('public/sources/' + name, 'utf8');
const bytes = (hex: string) => Buffer.from(hex.slice(2), 'hex').length;

test('snippet options separate editing and Vim from Lean tools', () => {
  const contract = { name: 'Counter.lean', text: 'import Omegyu', full: 'import Omegyu' };
  const lean = renderToStaticMarkup(createElement(Code, contract));
  expect(lean).toContain('Check');
  expect(lean).toContain('Build');
  expect(lean).toContain('Vim');
  const { artifact } = catalog.published['Counter.contract'];
  expect(lean).toContain('Published build');
  expect(lean).toContain(`Runtime ${bytes(artifact.deployedBytecode)} bytes`);
  expect(lean).toContain(`Creation ${bytes(artifact.bytecode)} bytes`);
  expect(lean).not.toContain(artifact.bytecode);
  const edit = renderToStaticMarkup(
    createElement(Code, { ...contract, check: false, build: false, vim: false }),
  );
  expect(edit).toContain('Edit');
  expect(edit).not.toMatch(/Check|Build|Vim/);
  const solidity = renderToStaticMarkup(
    createElement(Code, {
      name: 'Token.sol',
      language: 'solidity',
      text: 'contract Token {}',
      readOnly: false,
    }),
  );
  expect(solidity).toContain('Edit');
  expect(solidity).toContain('Vim');
  expect(solidity).not.toMatch(/Check|Build|Download|\.lean/);
});

test('read-only snippets preserve highlighting before CodeMirror loads', () => {
  const html = renderToStaticMarkup(
    createElement(Code, {
      name: 'Main.lean',
      language: 'lean',
      text: 'import Counter',
      readOnly: true,
    }),
  );
  expect(html).toContain('<span class="lean-kw">import</span>');
  expect(html).toContain('<span class="lean-type">Counter</span>');
  expect(html).not.toMatch(/Check|Build|Vim|Edit/);
  const command = 'git submodule update --init lean/native/gnark-crypto';
  expect(Array.from(fileTokens('shell', command), (t) => command.slice(t.from, t.to))).toEqual([
    '--init',
  ]);
});

test('artifact files contain the published contracts and both sides of every comparison', () => {
  const names = new Set(files.map((f) => f.name));
  for (const { artifact } of Object.values(catalog.published)) {
    const path = artifact.contractName + '.json';
    expect(names.has(path)).toBe(true);
    expect(JSON.parse(source(path))).toEqual(artifact);
  }
  for (const row of benchmark.results) {
    expect(source(row.name + '.sol')).toBe(
      readFileSync('../../lean/Examples/Solidity/' + row.name + '.sol', 'utf8'),
    );
    const json = JSON.parse(source(row.name + '.sol.json'));
    expect(json.bytecode.length).toBe(2 + 2 * row.solidity.init);
    expect(json.deployedBytecode.length).toBe(2 + 2 * row.solidity.runtime);
  }
  for (const file of files) {
    for (const name of file.imports ?? []) expect(names.has(name)).toBe(true);
    expect(search(file.name, [], []).some((e) => e.path === '/artifacts/?file=' + file.name)).toBe(
      true,
    );
  }
});

test('artifact highlighting keeps ranges ordered and the data intact', () => {
  for (const { name } of files) {
    const raw =
      name === 'imports.txt' ? readFileSync('public/runtime/' + name, 'utf8') : source(name);
    const { text, jumps } = displayFile(name, raw);
    if (name.endsWith('.json')) expect(JSON.parse(text)).toEqual(JSON.parse(raw));
    const lines = text.split('\n');
    for (const { line } of jumps) expect(lines[line - 1]).toBeTruthy();
    let last = 0;
    const kinds = new Set();
    for (const { from, to, kind } of fileTokens(fileLanguage(name), text)) {
      if (from < last || to <= from || to > text.length) throw Error(name + ' token at ' + from);
      last = to;
      kinds.add(kind);
    }
    if (name.endsWith('.sol')) expect(kinds).toContain('kw');
    if (name === 'Trace.json') expect(kinds).toContain('op');
    if (name.startsWith('Counter.') && name.endsWith('.txt')) {
      const compact = compactWords(text);
      expect(compact.split('\n')).toHaveLength(lines.length);

      expect(values(compact)).toEqual(values(text));
      expect(compact.length).toBeLessThan(text.length);
    }
  }
});
