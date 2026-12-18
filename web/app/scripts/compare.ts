import { readFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { compare } from './content/benchmark.ts';
import { compileSolidity } from './content/solidity.ts';
import { Workers } from './content/work.ts';

const app = resolve(import.meta.dirname, '..');
const folder = process.argv[2] ?? resolve(app, '../../lean/artifacts');
const workers = new Workers();
const report = await compare(
  app,
  (key) => JSON.parse(readFileSync(join(folder, key + '.json'), 'utf8')),
  await compileSolidity(app),
  (file, trace) =>
    workers.command(
      join(app, '../../lean'),
      'lake',
      ['--wfail', 'lean', file, '--', '-DwarningAsError=true', '--run', file, trace],
      180000,
      workers.limit,
    ),
);
console.log('Prague, revm %s, solc %s via-IR, %d runs', report.version, report.solc, report.runs);
console.table(
  report.results.flatMap(({ name, omegyu, solidity }) => [
    { name, language: 'Omegyu', ...omegyu },
    { name, language: 'Solidity', ...solidity },
  ]),
);
