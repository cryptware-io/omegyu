import { execFile, execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import type { JsonFragment } from 'ethers';

export const names = ['Escrow', 'Delegation', 'Airdrop', 'Vault'] as const;
export const solidityFiles = [...names, 'Settlement'].map((name) => name + '.sol');
export type Name = (typeof names)[number];
export type Artifact = { abi: JsonFragment[]; bytecode: string; deployedBytecode: string };
export type Solidity = Awaited<ReturnType<typeof compileSolidity>>;

type Output = {
  sources: Record<string, { id: number }>;
  errors?: { severity: string; formattedMessage: string }[];
  contracts: Record<
    string,
    Record<
      string,
      {
        abi: JsonFragment[];
        evm: { bytecode: { object: string }; deployedBytecode: { object: string } };
      }
    >
  >;
};

export async function compileSolidity(app: string) {
  const source = join(app, '../../lean/Examples/Solidity');
  const sources = Object.fromEntries(
    solidityFiles.map((file) => [file, { content: readFileSync(join(source, file), 'utf8') }]),
  );
  sources['Guide.sol'] = { content: readFileSync(join(app, 'snippets/Guide.sol'), 'utf8') };
  for (const file of ['Artifacts.sol', 'Deploy.s.sol']) {
    sources[file] = { content: readFileSync(join(app, '../../foundry/script', file), 'utf8') };
  }
  const settings = {
    viaIR: true,
    evmVersion: 'prague',
    optimizer: { enabled: true, runs: 200 },
    metadata: { bytecodeHash: 'none', appendCBOR: false },
    outputSelection: {
      '*': { '*': ['abi', 'evm.bytecode.object', 'evm.deployedBytecode.object'] },
    },
  };
  const version = execFileSync('solc', ['--version'], { encoding: 'utf8', timeout: 5000 }).match(
    /Version: (\S+)/,
  )?.[1];
  if (!version?.startsWith('0.8.33+'))
    throw new Error('Use the solc 0.8.33 toolchain in the flake.');
  const raw = await new Promise<string>((resolve, reject) => {
    const child = execFile(
      'solc',
      ['--standard-json', '--base-path', source, '--include-path', join(app, 'node_modules')],
      { timeout: 90000, maxBuffer: 8 * 1024 * 1024, encoding: 'utf8' },
      (error, stdout) => (error ? reject(error) : resolve(stdout)),
    );
    child
      .stdin!.on('error', reject)
      .end(JSON.stringify({ language: 'Solidity', sources, settings }));
  });
  const out = JSON.parse(raw) as Output;
  const errors = out.errors?.filter((e) => e.severity === 'error');
  if (errors?.length) throw new Error(errors.map((e) => e.formattedMessage).join('\n'));
  return {
    version,
    settings,
    sources,
    inputs: Object.keys(out.sources),
    get(name: Name): Artifact {
      const c = out.contracts[name + '.sol']![name]!;
      return {
        abi: c.abi,
        bytecode: '0x' + c.evm.bytecode.object,
        deployedBytecode: '0x' + c.evm.deployedBytecode.object,
      };
    },
  };
}
