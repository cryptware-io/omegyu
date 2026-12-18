import { AbiCoder, FunctionFragment, Interface } from 'ethers';
import type { Build } from '../../src/artifact.tsx';
import { actions, users } from '../../src/evm/model.ts';
import { join } from 'node:path';
import { compileSolidity } from './solidity.ts';
import { compare } from './benchmark.ts';
import { lakeLeanArgs } from './imports.ts';
import { mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';

// Name the deployed values explicitly. A module can define several contracts.
export const entries = {
  Counter: ['Counter.contract'],
  ExplicitLayout: ['Examples.ExplicitLayout.contract'],
  Requests: ['Examples.ManagedLimit.Requests.contract'],
  ManagedLimit: ['Examples.ManagedLimit.contract'],
  Airdrop: ['Examples.Airdrop.contract'],
  Escrow: ['Examples.Escrow.contract'],
  TokenReader: ['Examples.TokenReader.contract'],
  Delegation: ['Examples.Delegation.contract'],
  DoubleHash: ['Examples.DoubleHash.contract'],
  Quorum: ['Examples.Quorum.contract'],
  Verifier: ['Examples.Verifier.contract'],
  Wrapped: ['Examples.Wrapped.contract'],
  Vault: ['Omegyu.Std.Vault.contract'],
  ManagedToken: ['Examples.ManagedToken.contract'],
  Release: ['Examples.Release.contract'],
  Upgradeable: ['Examples.Upgradeable.first', 'Examples.Upgradeable.revision.contract'],
  Lending: ['Omegyu.Std.Lending.contract'],
  AMM: ['Omegyu.Std.AMM.contract'],
  Token: ['Omegyu.Std.Token.contract'],
  Loops: ['Tests.Gas.Loops.contract', 'Tests.Gas.Loops.Multi.contract'],
} as const;

const read = (file: string) => readFileSync(file, 'utf8');
const encode = (values: readonly unknown[]) =>
  values.map((x) =>
    JSON.stringify(x, (_, v) => {
      if (typeof v !== 'bigint') return v;
      return Number.isSafeInteger(Number(v)) ? Number(v) : String(v);
    }),
  );

// Generate editable inputs from Lean's typed ABI. Only the exact creation
// image can reuse a sample, including when the user rebuilds it in the browser.
export function examples(builds: string, published: Record<string, Build>) {
  const samples: Record<string, string[]> = {};
  for (const name of ['Quorum', 'Verifier'] as const) {
    const image = published[entries[name][0]]!;
    const api = new Interface(image.artifact.abi);
    const bytes = read(join(builds, name + '.input'));
    const inputs = encode(AbiCoder.defaultAbiCoder().decode(api.deploy.inputs, bytes));
    if (api.encodeDeploy(inputs.map((x) => JSON.parse(x))) !== bytes)
      throw new Error(name + ' input changed in the ABI round trip.');
    samples[image.creationHash] = inputs;
  }
  const verifier = published[entries.Verifier[0]]!;
  const api = new Interface(verifier.artifact.abi);
  const data = read(join(builds, 'Verifier.call'));
  const call = api.parseTransaction({ data });
  if (!call) throw new Error('Missing verifier method.');
  const args = encode(call.args);
  if (
    api.encodeFunctionData(
      call.fragment,
      args.map((x) => JSON.parse(x)),
    ) !== data
  )
    throw new Error('Verifier call changed in the ABI round trip.');
  const index = actions(verifier.artifact.abi).findIndex(
    (entry) => entry.type === 'function' && FunctionFragment.from(entry).selector === call.selector,
  );
  if (index < 0) throw new Error('Missing verifier action.');
  samples[verifier.creationHash + '/' + index] = args;
  return samples;
}

export function publishContracts(
  app: string,
  listings: Record<string, string>,
  counter: string,
  lake: (...args: string[]) => void,
) {
  const generated = join(app, 'src/generated');
  const driver = join(generated, 'Contracts.lean');
  const builds = join(generated, 'builds');
  rmSync(builds, { recursive: true, force: true });
  mkdirSync(builds);
  const builder = read(join(app, 'snippets/Build.lean'));
  const imports = builder.match(/^import .*$/gm)!.join('\n');
  const body = builder.replace(/^import .*$/gm, '');
  const commands = [
    ...Object.keys(entries)
      .filter((id) => id !== 'Counter')
      .map((id) => 'import ' + listings[id]),
    'import ' + listings.QuorumLaws,
    'import ' + listings.VerifierVectors,
    imports,
    counter,
    body,
    `open Omegyu Examples.Verifier

def writeVerifier (dir : System.FilePath) : IO Unit := do
  let key := Values.encode contract.ctorParams (toVal Vectors.key, ())
  let sig := IVerifier.verifyProof.sig
  let args := Values.encode sig.params (toVal Vectors.proof, toVal #v[(15 : U256), 5], ())
  let call := (Request.method sig args).data
  IO.FS.writeFile (dir / "Verifier.input") ("0x" ++ Hex.encode (wordBytes key))
  IO.FS.writeFile (dir / "Verifier.call") ("0x" ++ Hex.encode call)`,
    'def main (args : List String) : IO Unit := do',
    '  let dir : System.FilePath := args.headD "."',
    '  writeVerifier dir',
    '  let policy := Examples.Quorum.treasury ' + users.map((u) => u.address).join(' '),
    '  let args := Omegyu.Values.encode [Omegyu.Ty.of Examples.Quorum.Council] (Omegyu.toVal policy, ())',
    '  IO.FS.writeFile (dir / "Quorum.input") ("0x" ++ Omegyu.Hex.encode (Omegyu.wordBytes args))',
    ...Object.values(entries)
      .flat()
      .map(
        (name) =>
          '  IO.FS.writeFile (dir / "' +
          name +
          '.json") (<- IO.ofExcept (Omegyu.Site.build ' +
          name +
          '))',
      ),
  ];
  writeFileSync(driver, commands.join('\n') + '\n');
  lake(...lakeLeanArgs(driver, [builds]));
  const published = Object.fromEntries(
    Object.values(entries)
      .flat()
      .map((name) => [name, JSON.parse(read(join(builds, name + '.json')))]),
  );
  const samples = examples(builds, published);
  const registry = {
    entries: { ...entries, Many: ['Tests.Gas.Loops.Multi.contract'] },
    modules: Object.fromEntries(Object.keys(entries).map((key) => [listings[key] ?? key, key])),
  };
  // The build and tests compare all contracts. The browser needs only the
  // declaration names until it mounts an editor for a particular contract.
  writeFileSync(join(generated, 'contracts.json'), JSON.stringify({ ...registry, published }));
  writeFileSync(
    join(generated, 'declarations.json'),
    JSON.stringify({
      ...registry,
      names: Object.fromEntries(
        Object.entries(published).map(([name, build]) => [name, build.artifact.contractName]),
      ),
      samples,
      imports,
      builder: body,
    }),
  );
  return published;
}

export async function contracts(
  app: string,
  listings: Record<string, string>,
  counter: string,
  lake: (...args: string[]) => void,
) {
  const published = publishContracts(app, listings, counter, lake);
  const sol = compileSolidity(app);
  const benchmark = await compare(app, (key) => published[entries[key][0]!].artifact, sol);
  writeFileSync(join(app, 'src/generated/benchmark.json'), JSON.stringify(benchmark));
  return sol;
}
