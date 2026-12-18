import { readFileSync } from 'node:fs';
import { expect, test } from 'vitest';
import { compactWords, displayFile, fileTokens } from '../../src/file-syntax';
import files from '../../src/generated/files.json';
import benchmark from '../../src/generated/benchmark.json';
import catalog from '../../src/generated/contracts.json';
import { search } from '../../src/search-index';

const values = (s: string) => Array.from(s.matchAll(/0x[0-9a-f]+(?=#256)/gi), (m) => BigInt(m[0]));
const source = (name: string) => readFileSync('public/sources/' + name, 'utf8');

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
    for (const { from, to, kind } of fileTokens(name, text)) {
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
