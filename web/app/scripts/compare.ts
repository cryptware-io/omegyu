import { readFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { compare } from './content/benchmark.ts';

const app = resolve(import.meta.dirname, '..');
const folder = process.argv[2] ?? resolve(app, '../../lean/artifacts');
const report = await compare(app, (key) =>
  JSON.parse(readFileSync(join(folder, key + '.json'), 'utf8')),
);
console.log('Prague, revm %s, solc %s via-IR, %d runs', report.version, report.solc, report.runs);
console.table(
  report.results.flatMap(({ name, omegyu, solidity }) => [
    { name, language: 'Omegyu', ...omegyu },
    { name, language: 'Solidity', ...solidity },
  ]),
);
