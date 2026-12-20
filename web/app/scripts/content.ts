import { execFileSync } from 'node:child_process';
import { copyFileSync, mkdirSync, readFileSync, readdirSync, writeFileSync, rmSync } from 'node:fs';
import { resolve, join } from 'node:path';
import { browser, browserVersion } from './content/browser.ts';
import { hovers } from './content/hovers.ts';
import { projectImports, projectModules } from './content/imports.ts';
import { publishFiles } from './content/files.ts';
import { contracts } from './content/contracts.ts';
import { nativeLean } from './content/native.ts';
import { timed, Workers } from './content/work.ts';
import { digest } from './content/cache.ts';
import { exercises } from '../src/content/routes.ts';

const browserRoot = process.env.OMEGYU_BROWSER_LEAN;
if (!browserRoot) throw new Error('Use nix develop .#docs to load the browser toolchain.');
const app = resolve(import.meta.dirname, '..');
const lean = resolve(app, '../../lean');
const generated = join(app, 'src/generated');
const lasm = join(generated, 'lasm');
const runtime = join(app, 'public/runtime');
const sources = join(app, 'public/sources');
const checked = ['Withdraw', 'Access', 'Bitmap', 'Message'];
const listings = {
  Lending: 'Omegyu.Std.Finance.Lending',
  AMM: 'Omegyu.Std.Finance.AMM',
  Token: 'Omegyu.Std.ERC.Token',
  ManagedToken: 'Examples.Access.ManagedToken',
  Release: 'Examples.Upgrades.Release',
  Upgradeable: 'Examples.Upgrades.Upgradeable',
  ManagedLimit: 'Examples.Access.ManagedLimit',
  Requests: 'Examples.Access.ManagedLimit.Requests',
  RequestLaws: 'Examples.Access.ManagedLimit.Requests.Laws',
  LimitLaws: 'Examples.Access.ManagedLimit.Laws',
  ExplicitLayout: 'Examples.Storage.ExplicitLayout',
  DoubleHash: 'Examples.Crypto.DoubleHash',
  DoubleQuote: 'Tests.DoubleHash',
  Loops: 'Tests.Gas.Loops',
  Wrapped: 'Examples.Assets.Wrapped',
  Airdrop: 'Examples.Assets.Airdrop',
  Escrow: 'Examples.Assets.Escrow',
  Settlement: 'Omegyu.Std.Finance.Settlement',
  EscrowLaws: 'Examples.Assets.Escrow.Laws',
  Delegation: 'Examples.Access.Delegation',
  DelegationLaws: 'Examples.Access.Delegation.Laws',
  ClaimLaws: 'Examples.Assets.Airdrop.Laws',
  ClaimBound: 'Tests.Airdrop',
  Quorum: 'Examples.Access.Quorum',
  QuorumLaws: 'Examples.Access.Quorum.Laws',
  Verifier: 'Examples.Crypto.Verifier',
  VerifierTest: 'Tests.Verifier',
  VerifierLaws: 'Examples.Crypto.Verifier.Laws',
  VerifierVectors: 'Examples.Crypto.Verifier.Vectors',
  Groth16: 'Omegyu.Std.Crypto.Groth16.Basic',
  Vault: 'Omegyu.Std.ERC.Vault',
  Compiler: 'Omegyu.Compile.Contract',
  Passes: 'Omegyu.Ir.Pass',
  History: 'Omegyu.Compile.Law.Sound.History',
  HistoryLaws: 'Omegyu.Std.History.Law',
  Execution: 'Omegyu.Evm.Prague.Execution',
  TokenReader: 'Examples.Assets.TokenReader',
  TokenReaderLaws: 'Examples.Assets.TokenReader.Laws',
  Sound: 'Omegyu.Compile.Law.Sound',
  Capacity: 'Omegyu.Compile.Law.Sound.Capacity',
  Semantics: 'Omegyu.Ir.Semantics',
  Installed: 'Omegyu.Compile.Law.Sound.Installed',
  Assembly: 'Omegyu.Compile.Assembly.Law.Chain',
};
const workers = new Workers();
console.log('Using', workers.limit, 'workers for documentation.');
const read = (file: string) => readFileSync(file, 'utf8');
const snippets: Record<string, string> = {};
mkdirSync(lasm, { recursive: true });
const pinned = read(join(lean, 'lean-toolchain')).trim().split(':v').at(-1)!;
const version = execFileSync('lake', ['env', 'lean', '--version'], {
  cwd: lean,
  timeout: 30000,
  encoding: 'utf8',
});
const toolchain = /version ([^, ]+)/.exec(version)?.[1];
if (toolchain !== pinned && toolchain !== browserVersion)
  throw new Error(`Use Lean ${pinned} or ${browserVersion} for the documentation.`);
for (const [name, mod] of Object.entries(listings)) {
  snippets[name] = read(join(lean, mod.replaceAll('.', '/') + '.lean'));
}
// Typecheck the exact published text. Each snippet has its own environment.
const examples = [...checked, 'Counter', 'Openings', 'Linked', 'BlockHashes'];
for (const name of examples) {
  const file = join(app, 'snippets', name + '.lean');
  snippets[name] = read(file);
}
// Publish the input bounds that the native test module checks.
function section(name: string, start: string, end: string) {
  const source = snippets[name]!;
  const i = source.indexOf(start);
  const j = source.indexOf(end, i);
  if (i < 0 || j <= i) throw new Error('Missing section in ' + name);
  return source.slice(i, j).trimEnd();
}
snippets.Many = [
  'import Omegyu.Dsl.Deriving.Interface',
  'import Omegyu.Dsl.Budgets',
  '',
  'namespace Tests.Gas.Loops.Multi',
  'open Omegyu Omegyu.Dsl Omegyu.Evm.Gas',
  '',
  section('Loops', 'structure IRequest', '/--\ninfo: process'),
  '',
  section('Loops', 'def processCost', '/-- The second length'),
  '',
  'end Tests.Gas.Loops.Multi',
  '',
].join('\n');
snippets.CounterBudget = read(join(app, 'snippets/CounterBudget.lean.in')).replace(
  '-- Counter source',
  () => snippets.Counter!.trimEnd(),
);
const generatedExamples = ['Many', 'CounterBudget'];
for (const name of generatedExamples) {
  const path = join(generated, name + '.lean');
  writeFileSync(path, snippets[name]!);
}
const runner = read(join(app, 'snippets/Run.lean.in'));
const program = runner.replace(
  'open Lasm.UI.Mount',
  checked.map((x) => snippets[x]).join('\n') + '\nopen Lasm.UI.Mount',
);
// Keep Lasm's standalone project on the browser toolchain when the native pin changes.
writeFileSync(join(lasm, 'lean-toolchain'), `leanprover/lean4:v${browserVersion}\n`);
writeFileSync(join(lasm, 'Main.lean'), program);
// Run the actual compiler and the Prague model on the published counter.
const compile = join(generated, 'Trace.lean');
snippets.Trace = read(join(app, 'snippets/Trace.lean.in')).replace(
  '-- Counter source',
  () => snippets.Counter!,
);
writeFileSync(compile, snippets.Trace);
rmSync(sources, { recursive: true, force: true });
mkdirSync(sources, { recursive: true });
rmSync(runtime, { recursive: true, force: true });
mkdirSync(runtime, { recursive: true });
const reports = [
  ['HistoryReceipts', 'BlockHashes', '-- History source', 'history'],
  ['Paths', 'Openings', '-- Opening source', 'paths'],
] as const;
for (const [name, source, marker] of reports) {
  const file = join(generated, name + '.lean');
  snippets[name] = read(join(app, 'snippets', name + '.lean.in')).replace(
    marker,
    () => snippets[source]!,
  );
  writeFileSync(file, snippets[name]);
}
for (const [name, source] of Object.entries(snippets))
  writeFileSync(join(sources, name + '.lean'), source);
// Keep the module index out of the initial page load. Include only public Lean sources.
const modules: Record<string, string> = { Omegyu: read(join(lean, 'Omegyu.lean')) };
for (const base of ['Omegyu', 'Examples']) {
  const files = readdirSync(join(lean, base), { recursive: true, encoding: 'utf8' });
  for (const file of files.filter((x) => x.endsWith('.lean')).toSorted()) {
    const name = base + '.' + file.slice(0, -5).replace(/[/\\]/g, '.');
    modules[name] = read(join(lean, base, file));
  }
}
for (const [label, name] of Object.entries(listings)) modules[name] = snippets[label]!;
for (const name of [
  ...examples,
  'Trace',
  ...reports.map(([report]) => report),
  ...generatedExamples,
])
  modules[name] = snippets[name]!;
// The explorer reads one immutable file. Only full-text search needs the
// combined source corpus.
const addresses: Record<string, string> = {};
for (const [name, source] of Object.entries(modules)) {
  const path = 'lean-' + digest(source).slice(0, 24) + '.lean';
  writeFileSync(join(sources, path), source);
  addresses[name] = '/sources/' + path;
}
writeFileSync(join(generated, 'modules.json'), JSON.stringify(addresses));
const catalog = JSON.stringify(modules);
const index = 'sources/modules-' + digest(catalog).slice(0, 16) + '.json';
writeFileSync(join(app, 'public', index), catalog);
writeFileSync(
  join(generated, 'index.json'),
  JSON.stringify({ index: '/' + index, modules: Object.keys(modules).length, toolchain }),
);
// Construct the entire input graph before starting either compiler. Lake
// materializes shared imports once before independent readers run in parallel.
const graph = projectModules(
  (name) => modules[name] ?? read(join(lean, name.replaceAll('.', '/') + '.lean')),
);
const imports = new Set(
  Object.keys(modules).flatMap((name) => graph.get(name).imports.map((dep) => dep.name)),
);
const vault = join(app, 'scripts/Vault.lean');
const dependencies = new Set([
  ...Object.values(listings),
  ...imports,
  ...[
    vault,
    join(app, 'snippets/Build.lean'),
    join(app, 'snippets/Samples.lean.in'),
    join(lean, 'scripts/Compare.lean'),
  ].flatMap((file) => projectImports(read(file))),
]);

async function native() {
  const host = await nativeLean(app, dependencies, graph, version, workers);
  const [sol] = await Promise.all([
    timed('Contracts and benchmarks', () => contracts(app, listings, snippets.Counter!, host)),
    host.report(compile, sources, [
      'Counter.json',
      'Counter.ir.txt',
      'Counter.optimized.txt',
      'Counter.assembly.txt',
      'Trace.json',
    ]),
    host.report(vault, join(generated, 'vault.json')),
    ...reports.map(([name, , , report]) =>
      host.report(join(generated, name + '.lean'), join(generated, report + '.json')),
    ),
    ...examples.map((name) => host.check(join(app, 'snippets', name + '.lean'))),
    ...generatedExamples.map((name) => host.check(join(generated, name + '.lean'))),
    timed('Editor data', () => hovers(app, modules, addresses, listings, host)),
  ]);
  publishFiles(app, sol);
}

await Promise.all([
  native(),
  timed('Lasm', () =>
    workers.command(
      lasm,
      join(app, 'node_modules/.bin/lasm'),
      ['build', 'Main.lean', '--target', 'browser'],
      600000,
    ),
  ),
  browser(browserRoot, runtime, generated, imports, graph, workers),
]);
for (const file of readdirSync(join(lasm, 'dist'))) {
  if (file.endsWith('.wasm') || file.endsWith('.js') || file.endsWith('.txt'))
    copyFileSync(join(lasm, 'dist', file), join(runtime, file));
}

const artifact = JSON.parse(read(join(sources, 'Counter.json')));
const trace = JSON.parse(read(join(sources, 'Trace.json')));
// Pin the inventory independently of execution results.
const fixtureIndex = read(join(lean, 'testdata/ethereum/Prague/index.jsonl'));
if (digest(fixtureIndex) !== 'c58d21edf27a0e439f72452a109a1c14819f2912752dceb820a8d1fd89035504')
  throw new Error('Prague fixture index changed. Check the pinned release and case inventory.');
const entries = fixtureIndex.trim().split('\n');
const cases: Record<string, number> = {};
for (const line of entries) {
  const { fork, format } = JSON.parse(line);
  if (fork !== 'Prague') throw new Error('Unexpected fork in Prague fixture index.');
  cases[format] = (cases[format] ?? 0) + 1;
}
const fixtures = { release: 'v21.0.3', total: entries.length, cases };
// Keep the playground independent of the guide's compiler listings.
const playable = new Set<string>(exercises.map(({ id }) => id));
const playground: Record<string, string> = {};
const guide: Record<string, string> = {};
for (const [name, text] of Object.entries(snippets)) {
  const group = playable.has(name) ? playground : guide;
  group[name] = text;
}
for (const id of playable)
  if (!playground[id]) throw new Error('Missing playground source for ' + id);
writeFileSync(join(generated, 'playground.json'), JSON.stringify(playground));
writeFileSync(join(generated, 'guide.json'), JSON.stringify(guide));
// The home page and the title illustrations only need the counter. Resolve
// proof links here so readers needn't download the files to find a line.
function theorem(name: keyof typeof listings, declaration: string) {
  const line =
    snippets[name]!.split('\n').findIndex((s) => s.startsWith('theorem ' + declaration + ' ')) + 1;
  if (!line) throw new Error('Missing theorem ' + name + '.' + declaration);
  return { module: listings[name], line, declaration };
}
writeFileSync(
  join(generated, 'counter.json'),
  JSON.stringify({
    source: snippets.Counter,
    ir: read(join(sources, 'Counter.ir.txt')),
    artifact,
    fixtures,
    deployment: theorem('History', 'Checked.deploy_calls_sound'),
    transaction: theorem('Execution', 'transaction'),
  }),
);
writeFileSync(join(generated, 'trace.json'), JSON.stringify(trace));
console.log('Checked', Object.keys(snippets).length, 'Lean listings.');
