import { readdirSync, readFileSync } from 'node:fs';
import { expect, test } from 'vitest';
import { examples } from '../../src/content/routes';
import { snippets } from '../../src/content/topic';
import counter from '../../src/generated/counter.json';
import solidity from '../../src/generated/solidity.json';
import manifest from '../../src/generated/checker.json';
import { createHash } from 'node:crypto';
import trace from '../../src/generated/trace.json';
import vault from '../../src/generated/vault.json';
import catalog from '../../src/generated/index.json';
import hints from '../../src/generated/hovers.json';
import { search, sections } from '../../src/search-index';
import { indexModules, searchSource } from '../../src/search-source';
import sourcesByName from '../../src/generated/modules.json';
import { gunzipSync } from 'node:zlib';

test('the Foundry guide indexes the deployed scripts and links to the same source files', async () => {
  for (const file of ['Artifacts.sol', 'Deploy.s.sol'] as const) {
    const script = readFileSync('../../foundry/script/' + file, 'utf8');
    expect(solidity[file]).toBe(script);
    expect(readFileSync('public/sources/' + file, 'utf8')).toBe(script);
  }
  const guide = (await sections()).filter((entry) => entry.path.startsWith('/docs/deployment/'));
  for (const text of [
    'vm.getCode',
    'constructor(uint256)',
    'upgradeToAndCall',
    'Compile.writeArtifacts',
  ]) {
    expect(
      guide.some((entry) => entry.summary.includes(text)),
      text,
    ).toBe(true);
  }
});

test('the execution guide quotes the native template and its launch command', async () => {
  const example = (await sections()).find(
    (entry) => entry.path === '/docs/execution/#run-the-interpreter-locally',
  );
  expect(example?.summary).toContain('nix develop -c lake exe replay');
  const source = readFileSync('../../nix/native-template/Main.lean', 'utf8');
  expect(example?.summary).toContain(source.trim().replace(/\s+/g, ' '));
});

test('the guide and interface use ASCII outside published source files', () => {
  const paths = readdirSync('src', { recursive: true, encoding: 'utf8' });
  for (const path of paths) {
    if (path.startsWith('generated/') || !/\.(?:tsx?|css)$/.test(path)) continue;
    expect(readFileSync('src/' + path, 'utf8'), path).not.toMatch(/\P{ASCII}|&(?:nbsp|middot);/u);
  }
});

test('Lasm and the browser checker use the same Lean version', () => {
  const pin = readFileSync('src/generated/lasm/lean-toolchain', 'utf8').trim();
  expect(pin).toBe(`leanprover/lean4:v${manifest.version}`);
});

test('published examples match both the checked files and the Lasm input', () => {
  const program = readFileSync('src/generated/lasm/Main.lean', 'utf8');
  for (const { id } of examples) {
    const source = readFileSync('snippets/' + id + '.lean', 'utf8');
    expect(snippets[id]).toBe(source);
    expect(program).toContain(source);
    expect(readFileSync('public/sources/' + id + '.lean', 'utf8')).toBe(source);
  }
});
function read(path: string) {
  const buffer = readFileSync('public' + path);
  expect(path).toContain(createHash('sha256').update(buffer).digest('hex').slice(0, 24));
  return buffer;
}

test('method certificates use the same declarations in the guide and the playground', () => {
  const { DoubleHash, Many, Quorum, Airdrop, ManagedLimit, TokenReader, Verifier, CounterBudget } =
    snippets;
  for (const program of [DoubleHash, Many, Quorum, Airdrop, ManagedLimit, TokenReader, Verifier]) {
    expect(program).toContain('def certified := certify_equations contract');
    expect(program).toContain('.method ');
  }
  expect(CounterBudget).toContain('def certified := certify_contract contract');
  expect(DoubleHash).toContain('.method IDoubleHash.hash256.sig 80 (.limits hashCost)');
  expect(Many).toContain('.method IRequest.process.sig (.args [64, 64, 2]) (.limits processCost)');
  expect(Quorum).toContain('.cases (.between 1 12) approvalCase');
  expect(Airdrop).toContain('.method IAirdrop.claim.sig 32 (.replies fun siblings =>');
  expect(Verifier).toContain('.method IVerifier.verifyProof.sig (.total 229_710)');
});

test('the static host carries the browser compiler and all listed Lean modules', () => {
  const root = process.env.OMEGYU_BROWSER_LEAN!;
  const modules = new Set<string>();
  const sizes: Record<string, number> = manifest.sizes;
  let bytes = 0;

  const wasm = createHash('sha256');
  for (const path of manifest.binary) {
    const file = read(path);
    expect(sizes[path]).toBe(file.byteLength);
    bytes += file.length;
    wasm.update(gunzipSync(file));
  }
  expect(wasm.digest('hex')).toBe(
    createHash('sha256')
      .update(readFileSync(root + '/wasm/bin/lean.wasm'))
      .digest('hex'),
  );
  expect(read(manifest.glue).equals(readFileSync(root + '/wasm/bin/lean.js'))).toBe(true);
  expect(read(manifest.worker).equals(readFileSync('scripts/worker.js'))).toBe(true);
  for (const files of [manifest.core, manifest.library]) {
    for (const path of files) {
      const file = read(path);
      expect(sizes[path]).toBe(file.byteLength);
      bytes += file.length;
      const unpacked = gunzipSync(file);
      let cursor = unpacked.indexOf(10) + 1;
      const entries: [string, number][] = JSON.parse(unpacked.toString('utf8', 0, cursor));
      for (const [name, size] of entries) {
        if (name.endsWith('.olean')) modules.add(name.slice(0, -6).replaceAll('/', '.'));
        cursor += size;
      }
      expect(cursor).toBe(unpacked.length);
    }
    if (files === manifest.core) expect(bytes).toBe(manifest.coreBytes);
  }
  expect(bytes).toBe(manifest.bytes);
  expect(modules.size).toBe(manifest.modules);
  expect([...modules].toSorted()).toEqual(
    readFileSync('public/runtime/imports.txt', 'utf8').trim().split('\n'),
  );
  const files = JSON.parse(readFileSync('public' + catalog.index, 'utf8'));
  for (const name of Object.keys(files)) {
    if (name === 'Omegyu' || name.startsWith('Omegyu.')) expect(modules.has(name), name).toBe(true);
  }
  for (const source of Object.values(files as Record<string, string>)) {
    for (const [, name] of source.matchAll(/^import\s+([\w.]+)/gm))
      expect(modules.has(name!), name).toBe(true);
  }
  expect(modules.has('Examples.Assets.Airdrop.Laws')).toBe(true);
  expect(modules.has('OmegyuNative')).toBe(false);
  expect(modules.has('OmegyuFFI')).toBe(false);
}, 30000);

test('each lazy library file matches the same source in full-text search', () => {
  const files = JSON.parse(readFileSync('public' + catalog.index, 'utf8'));
  expect(Object.keys(sourcesByName).toSorted()).toEqual(Object.keys(files).toSorted());
  for (const [name, path] of Object.entries(sourcesByName))
    expect(read(path).toString('utf8'), name).toBe(files[name]);
});

test('the library serves hover data and valid targets for published files', () => {
  const modules: Record<string, string> = JSON.parse(
    readFileSync('public' + catalog.index, 'utf8'),
  );
  const data: Record<string, string> = hints.files;
  const counts = new Map(
    Object.entries(modules).map(([name, file]) => [name, file.split('\n').length]),
  );
  let links = 0;
  for (const [name, count] of counts) {
    const blob = readFileSync('public' + data[name], 'utf8');
    const rows: [number, number, number, string, [string, number] | null][] = JSON.parse(blob);
    for (const [line, from, to, , target] of rows) {
      if (line < 1 || line > count || from < 0 || to <= from)
        throw new Error('Invalid hover in ' + name);
      if (!target) continue;
      const [mod, n] = target;
      if (n < 1 || n > (counts.get(mod) ?? 0))
        throw new Error('Invalid definition target in ' + name + ' for ' + mod);
      links++;
    }
  }
  expect(links).toBeGreaterThan(0);
});

test('inferred fold results show the expression type and method aliases link to their source', () => {
  type Row = [number, number, number, string, [string, number] | null];
  function hover(name: 'Quorum' | 'Vault', needle: string, token: string) {
    const lines = snippets[name].split('\n');
    const line = lines.findIndex((s) => s.includes(needle));
    const rows: Row[] = JSON.parse(readFileSync('public' + hints.files[name], 'utf8'));
    const row = rows.find(([n, a, b]) => n === line + 1 && lines[line]!.slice(a, b) === token);
    if (!row) throw new Error('Missing hover for ' + token + ' in ' + name);
    return row;
  }
  const count = hover('Quorum', 'let count', 'count')[3];
  expect(count).toContain('Ty.u256');
  expect(count).not.toContain('AsExpr.exact');
  const method = 'IERC4626.withdraw.Handler.Given';
  const target = hover('Vault', method, method)[4];
  const modules: Record<string, string> = JSON.parse(
    readFileSync('public' + catalog.index, 'utf8'),
  );
  expect(target).not.toBeNull();
  expect(modules[target![0]]!.split('\n')[target![1] - 1]).toContain('withdraw (assets');
});

test('the vault chapter uses the checked budgets and separates each token charge', () => {
  expect(snippets.Vault).toBe(readFileSync('../../lean/Omegyu/Std/ERC/Vault.lean', 'utf8'));
  expect(vault.methods).toHaveLength(26);
  expect(new Set(vault.methods.map((m) => m.method)).size).toBe(vault.methods.length);
  expect(vault.replyWords).toBe(4);
  expect(vault.methods.find((m) => m.method === 'deposit')).toMatchObject({
    local: 77298,
    children: 68754,
    gas: 146052,
    child: 'transferFrom',
  });
  for (const row of vault.methods) {
    expect(row.gas).toBe(row.local + row.children);
    expect(row.children > 0).toBe(Boolean(row.child));
  }
});

test('counter traces address the installed bytes and stay within the reported ceilings', () => {
  for (const key of ['creation', 'first', 'again', 'read'] as const) {
    const r = trace[key];
    const code = (
      key === 'creation' ? counter.artifact.bytecode : counter.artifact.deployedBytecode
    ).slice(2);
    for (const s of r.steps) expect(code.slice(2 * s.pc, 2 * s.pc + s.bytes.length)).toBe(s.bytes);
    expect(r.gross).toBeLessThanOrEqual(r.bound.gas);
    expect(r.memory).toBeLessThanOrEqual(r.bound.memory);
    expect(r.stack).toBeLessThanOrEqual(r.bound.stack);
    expect(r.gross + r.intrinsic).toBe(r.used);
  }
  expect(trace.quotes).toHaveLength(1025);
});

test('counter history includes rejected calldata and checks every settled value', () => {
  const rows = trace.checkpoints;
  expect(rows.map((r) => r.stored)).toEqual([1, 1, 2, 2]);
  expect(rows.map((r) => r.success)).toEqual([true, false, true, true]);
  expect(rows[1]).toMatchObject({ input: 'ffffffff', used: 21160 });
  expect(rows.filter((r) => r.success).map((r) => [r.input, r.used])).toEqual(
    [trace.first, trace.again, trace.read].map((r) => [r.input, r.used]),
  );
  for (const row of rows) expect(row.used).toBeLessThanOrEqual(row.bound);
});

test('Solidity lessons quote checked files and index both languages', async () => {
  for (const [name, text] of Object.entries(solidity))
    expect(readFileSync('public/sources/' + name, 'utf8')).toBe(text);
  const { Counter, CounterBudget, BlockHashes } = snippets;
  expect(CounterBudget).toContain(Counter.trim());
  expect(CounterBudget).toContain(
    '.total ' + trace.first.bound.gas.toLocaleString('en-US').replaceAll(',', '_'),
  );
  expect(BlockHashes).toBe(readFileSync('snippets/BlockHashes.lean', 'utf8'));
  const all = await sections();
  const entry = (path: string) => all.find((s) => s.path === path)?.summary;
  const signatures = entry('/docs/from-solidity/#start-with-the-interface');
  expect(signatures).toContain('interface ICounter');
  expect(signatures).toContain('count : View U256');
  expect(entry('/docs/gas-budgets/#make-lean-enforce-the-limit')).toContain('certify_contract');
  expect(entry('/docs/execution/#read-historical-block-hashes')).toContain('c.withHistory');
});

test('search ranks pages and declarations and links to the matching line', async () => {
  const files = JSON.parse(readFileSync('public' + catalog.index, 'utf8'));
  const entries = indexModules(files);
  const all = await sections();
  const results = (q: string) => search(q, all, searchSource(q, entries));
  expect(results('compiler')[0]?.path).toBe('/docs/compiler/');
  for (const query of [
    'gas across contracts',
    'linked contracts',
    'linked-contracts',
    'gas composition',
  ])
    expect(results(query)[0]?.path, query).toBe('/docs/linked-contracts/');
  expect(
    results('certify_links').some((e) => e.path === '/docs/linked-contracts/#set-a-gas-limit'),
  ).toBe(true);
  const theorem = results('deploy_calls_sound')[0]!;
  expect(theorem.path).toMatch(/^\/source\/\?module=Omegyu.Compile.Law.Sound.History#L\d+$/);
  expect(files[theorem.title].split('\n')[Number(theorem.path.split('#L')[1]) - 1]).toContain(
    'theorem Checked.deploy_calls_sound',
  );
  expect(results('16180339887498948482045868343656')).toHaveLength(0);
  expect(results('quorum').some((e) => e.path === '/playground/?example=Quorum')).toBe(true);
  expect(
    results('stack height').some((e) => e.path === '/docs/resources/#read-a-certificate'),
  ).toBe(true);
});
