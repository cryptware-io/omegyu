import { readFileSync, writeFileSync } from 'node:fs';
import { join, basename, posix } from 'node:path';
import { deepStrictEqual } from 'node:assert';
import { names, type compileSolidity } from './solidity.ts';

const read = (path: string) => readFileSync(path, 'utf8');

// Quote the commands that ship with the starter and the downstream guide.
function deployment(app: string) {
  const source = (file: string) => read(join(app, '../..', file));
  const guide = ['docs/getting-started.md', 'foundry/README.md', 'lean/native/README.md']
    .map(source)
    .join('\n');
  const blocks = Array.from(guide.matchAll(/^```\w+\n([\s\S]*?)^```/gm), (m) => m[1]!.trim());
  function block(prefix: string) {
    const matches = blocks.filter((text) => text.startsWith(prefix));
    if (matches.length !== 1) throw new Error('Expected one deployment example for ' + prefix);
    return matches[0]!;
  }
  return {
    install: block('mkdir counter'),
    project: block('lake +'),
    dependency: block('[[require]]'),
    counter: source('foundry/Counter.lean').trim(),
    exporter: block('import Counter'),
    build: block('lake --wfail build Counter +'),
    chain: block('anvil '),
    signer: block('RPC='),
    cast: block('jq '),
    forge: block('forge script script/Deploy.s.sol:DeployCounter'),
    proxy: block('forge script script/Deploy.s.sol:DeployProxy'),
    upgrade: block('forge script script/Deploy.s.sol:UpgradeCounter'),
    native: block('nix flake init'),
    replay: source('nix/native-template/Main.lean').trim(),
  };
}

// Index only products of this build. The same directory holds internal
// data for the Lean worker and the hover cache.
export function publishFiles(app: string, sol: ReturnType<typeof compileSolidity>) {
  const out = join(app, 'public/sources');
  const generated = join(app, 'src/generated');
  writeFileSync(join(generated, 'deployment.json'), JSON.stringify(deployment(app)));
  writeFileSync(
    join(generated, 'solidity.json'),
    JSON.stringify(
      Object.fromEntries(Object.entries(sol.sources).map(([name, file]) => [name, file.content])),
    ),
  );
  const files: {
    name: string;
    group: string;
    title: string;
    module?: string;
    imports?: string[];
  }[] = [];
  const json = (name: string, data: unknown) =>
    writeFileSync(join(out, name), JSON.stringify(data, null, 2) + '\n');
  for (const [name, title] of [
    ['Counter.ir.txt', 'Word IR'],
    ['Counter.optimized.txt', 'Optimized IR'],
    ['Counter.assembly.txt', 'Assembly'],
    ['Counter.json', 'Bytecode & ABI'],
    ['Trace.json', 'Execution trace'],
  ] as const) {
    read(join(out, name));
    files.push({ name, title, group: 'Counter' });
  }
  type Published = { artifact: { contractName: string } };
  const catalog: {
    entries: Record<string, string[]>;
    published: Record<string, Published>;
    modules: Record<string, string>;
  } = JSON.parse(read(join(generated, 'contracts.json')));
  for (const [id, { artifact }] of Object.entries(catalog.published)) {
    const name = artifact.contractName + '.json';
    if (id === 'Counter.contract') {
      deepStrictEqual(artifact, JSON.parse(read(join(out, name))));
      continue;
    }
    const module = Object.keys(catalog.modules).find((m) =>
      catalog.entries[catalog.modules[m]!]!.includes(id),
    );
    if (!module) throw Error('No source for ' + id);
    files.push({ name, title: name, group: 'Omegyu builds', module });
    json(name, artifact);
  }
  const inputs = new Set(sol.inputs);
  for (const input of sol.inputs.toSorted()) {
    const own = Object.hasOwn(sol.sources, input);
    if (
      !own &&
      (!input.startsWith('@openzeppelin/contracts/') ||
        posix.normalize(input) !== input ||
        !input.endsWith('.sol'))
    )
      throw Error('Unrecognized solc input ' + input);
    const name = basename(input);
    const text = own ? sol.sources[input]!.content : read(join(app, 'node_modules', input));
    const imports = Array.from(text.matchAll(/^import\s+[^;]*?['"]([^'"]+)['"]\s*;/gm), (m) => {
      const path = m[1]!.startsWith('.') ? posix.join(posix.dirname(input), m[1]!) : m[1]!;
      if (!inputs.has(path)) throw Error('Missing Solidity source ' + path);
      return basename(path);
    });
    files.push({ name, title: name, group: own ? 'Solidity' : 'OpenZeppelin', imports });
    writeFileSync(join(out, name), text);
  }
  for (const contract of names) {
    const name = contract + '.sol.json';
    files.push({ name, title: name, group: 'Solidity builds' });
    json(name, sol.get(contract));
  }
  files.push({ name: 'benchmark.json', title: 'Size & gas', group: 'Solidity' });
  json('benchmark.json', JSON.parse(read(join(generated, 'benchmark.json'))));
  files.push({ name: 'imports.txt', title: 'Lean imports', group: 'Browser' });
  if (new Set(files.map((f) => f.name)).size !== files.length)
    throw Error('Duplicate artifact filename');
  writeFileSync(join(generated, 'files.json'), JSON.stringify(files));
}
