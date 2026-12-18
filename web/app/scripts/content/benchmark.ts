import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { AbiCoder, Interface, concat, getAddress, hexlify, keccak256, toBeHex } from 'ethers';
import { wasmUrl } from 'revm-wasm/wasm-url';
import { openChain, type Chain } from '../../src/evm/chain.ts';
import { type Artifact, type Name, names, compileSolidity } from './solidity.ts';

const owner = getAddress('0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266');
const other = getAddress(toBeHex(0xa11ce, 20));
const actors = [owner, other];
const gasLimit = 10_000_000;

// Include outputs, mutability and indexed fields. Parameter labels and
// storage addresses have no effect on the ABI encoding.
function surface(artifact: Artifact) {
  const api = new Interface(artifact.abi);
  const signatures = [api.deploy.format('minimal')];
  api.forEachFunction((f) => signatures.push(f.format('minimal')));
  api.forEachEvent((f) => signatures.push(f.format('minimal')));
  api.forEachError((f) => signatures.push(f.format('minimal')));
  return signatures.toSorted();
}

type Frame = {
  sender: string;
  target: string;
  create: boolean;
  data: string;
  time: number;
  gas: number;
  success: boolean;
  output: string;
};
type Sample = { method: string; gas: number };
type Stats = {
  method: string;
  init: number;
  runtime: number;
  deploy: number;
  first: number;
  repeat: number;
};

function exercise(chain: Chain, name: Name, image: Artifact, token: Artifact) {
  const steps: Frame[] = [];
  const observations: unknown[] = [];
  let time = 1;
  function send(label: string, data: string, to?: string, sender = owner, expected = true) {
    const { address, result } = chain.run({
      from: sender,
      ...(to ? { to } : {}),
      data,
      timestamp: BigInt(time),
      gasLimit: BigInt(gasLimit),
    });
    const output = hexlify(result.returnData);
    const gas = Number(result.gasUsed);
    assert.equal(result.status, expected ? 'success' : 'revert', label + ' ' + output.slice(0, 74));
    steps.push({
      sender,
      target: address,
      create: !to,
      data,
      time,
      gas,
      success: expected,
      output,
    });
    observations.push({
      label,
      address,
      sender,
      time,
      data: to ? data : undefined,
      output: to ? output : undefined,
      success: expected,
      logs: result.logs,
    });
    return { address, output, gas };
  }
  function deploy(artifact: Artifact, params: unknown[]) {
    const api = new Interface(artifact.abi);
    const init = concat([artifact.bytecode, api.encodeDeploy(params)]);
    const deployed = send('create ' + name, init);
    const code = chain.code(deployed.address);
    assert(code && code.length > 0 && code.length <= 24576);
    assert.equal(code.length, (artifact.deployedBytecode.length - 2) / 2);
    assert.equal(hexlify(code), deployed.output);
    function invoke(
      method: string,
      args: unknown[],
      expected: unknown[] | false = [],
      sender = owner,
    ) {
      const { output, gas } = send(
        method,
        api.encodeFunctionData(method, args),
        deployed.address,
        sender,
        expected !== false,
      );
      if (expected !== false)
        assert.equal(output, api.encodeFunctionResult(method, expected), name + '.' + method);
      return { method, gas };
    }
    return { invoke, address: deployed.address, runtime: code.length, deploy: deployed.gas };
  }
  const stats = (
    contract: { runtime: number; deploy: number },
    first: Sample,
    repeat: Sample,
  ): Stats => {
    assert.equal(first.method, repeat.method);
    return {
      method: first.method,
      init: (image.bytecode.length - 2) / 2,
      runtime: contract.runtime,
      deploy: contract.deploy,
      first: first.gas,
      repeat: repeat.gas,
    };
  };
  function scenario(): Stats {
    if (name === 'Delegation') {
      const registry = deploy(image, []);
      const run = registry.invoke;
      const op = toBeHex(0xb0b, 20);
      const scope = toBeHex(42, 32);
      const first = run('grant', [op, scope, 5]);
      const repeat = run('grant', [op, scope, 9]);
      run('grant', [op, scope, 0], [], other);
      time = 5;
      run('allowed', [owner, op, scope], [true]);
      run('allowed', [owner, op, toBeHex(43, 32)], [false]);
      time = 9;
      run('allowed', [owner, op, scope], [false]);
      run('grant', [op, scope, 20]);
      run('grant', [op, scope, 0]);
      run('allowed', [owner, op, scope], [false]);
      return stats(registry, first, repeat);
    }

    // Every pair starts with identical token code, supply, nonce and addresses.
    const asset = deploy(token, [1000]);
    if (name === 'Airdrop') {
      const leaf = (i: number) =>
        keccak256(
          keccak256(
            AbiCoder.defaultAbiCoder().encode(['uint256', 'address', 'uint256'], [i, other, 100]),
          ),
        );
      const root = keccak256(concat([leaf(0), leaf(1)].toSorted()));
      const drop = deploy(image, [asset.address, root]);
      const claim = (i: number, amount = 100) => [i, other, amount, [leaf(1 - i)]];
      asset.invoke('transfer', [drop.address, 200], [true]);
      drop.invoke('claim', claim(0, 99), false);
      const first = drop.invoke('claim', claim(0));
      const repeat = drop.invoke('claim', claim(1));
      drop.invoke('claim', claim(1), false);
      drop.invoke('isClaimed', [0], [true]);
      drop.invoke('isClaimed', [1], [true]);
      drop.invoke('merkleRoot', [], [root]);
      drop.invoke('token', [], [asset.address]);
      asset.invoke('balanceOf', [other], [200]);
      return stats(drop, first, repeat);
    }
    if (name === 'Escrow') {
      const escrow = deploy(image, [asset.address, other, 5]);
      const run = escrow.invoke;
      run('terms', [], [[asset.address, owner, other, 5]]);
      run('fund', [1], false);
      run('balance', [], [0]);
      asset.invoke('approve', [escrow.address, 500], [true]);
      run('fund', [100], false, other);
      time = 2;
      const first = run('fund', [100]);
      const repeat = run('fund', [100]);
      time = 3;
      run('settle', [], false, other);
      run('balance', [], [200]);
      run('settle', []);
      asset.invoke('balanceOf', [other], [200]);
      run('settle', [], false);
      time = 4;
      run('fund', [60]);
      time = 5;
      run('fund', [1], false);
      run('settle', [], [], other);
      run('balance', [], [0]);
      asset.invoke('balanceOf', [owner], [800]);
      asset.invoke('balanceOf', [escrow.address], [0]);
      return stats(escrow, first, repeat);
    }
    const vault = deploy(image, [asset.address]);
    const run = vault.invoke;
    asset.invoke('approve', [vault.address, 500], [true]);
    const first = run('deposit', [100, owner], [100_000_000]);
    const repeat = run('deposit', [100, owner], [100_000_000]);
    run('name', [], ['Vault Share']);
    run('symbol', [], ['vAST']);
    run('decimals', [], [24]);
    run('asset', [], [asset.address]);
    run('totalAssets', [], [200]);
    run('totalSupply', [], [200_000_000]);
    run('balanceOf', [owner], [200_000_000]);
    const capacity = (2n ** 256n - 1n) / 1_000_000n - 201n;
    run('maxDeposit', [owner], [capacity]);
    run('maxMint', [owner], [capacity * 1_000_000n]);
    run('maxWithdraw', [owner], [200]);
    run('maxRedeem', [owner], [200_000_000]);
    run('approve', [other, 10], [true]);
    run('transfer', [other, 100], [true]);
    run('transferFrom', [owner, other, 11], false, other);
    run('transferFrom', [owner, other, 4], [true], other);
    run('allowance', [owner, other], [6]);
    run('donate', [1]);
    run('convertToShares', [5], [4_975_247]);
    run('previewDeposit', [5], [4_975_247]);
    run('convertToAssets', [5_000_000], [5]);
    run('previewRedeem', [5_000_000], [5]);
    run('previewWithdraw', [5], [4_975_248]);
    run('previewMint', [5_000_000], [6]);
    run('mint', [5_000_000, owner], [6]);
    run('withdraw', [1, owner, owner], [990_385]);
    run('redeem', [1_000_000, owner, owner], [1]);
    run('totalAssets', [], [205]);
    asset.invoke('balanceOf', [vault.address], [205]);
    return stats(vault, first, repeat);
  }
  const costs = scenario();
  return { steps, observations, costs };
}

export async function compare(
  app: string,
  artifact: (name: Name | 'Token') => Artifact,
  sol = compileSolidity(app),
) {
  const token = artifact('Token');
  const wasm = await WebAssembly.compile(Uint8Array.from(readFileSync(wasmUrl)));
  const cases = [];
  const results = [];
  let version = '';
  let revision = '';
  for (const name of names) {
    const ref = sol.get(name);
    const actual = artifact(name);
    assert.deepEqual(surface(actual), surface(ref), name + ' public ABI');
    const chain = await openChain(wasm, actors);
    version = chain.version;
    revision = chain.revision;
    const lean = exercise(chain, name, actual, token);
    const solidity = exercise(await openChain(wasm, actors), name, ref, token);
    assert.deepEqual(lean.observations, solidity.observations, name + ' transaction results');
    cases.push({ name, actors, steps: lean.steps });
    results.push({ name, omegyu: lean.costs, solidity: solidity.costs, steps: lean.steps.length });
  }
  const scratch = join(app, '.artifacts');
  mkdirSync(scratch, { recursive: true });
  const trace = join(scratch, 'comparison.json');
  writeFileSync(trace, JSON.stringify(cases));
  execFileSync(
    'lake',
    ['env', 'lean', '-DwarningAsError=true', '--run', 'scripts/Compare.lean', trace],
    {
      cwd: join(app, '../../lean'),
      timeout: 180000,
      stdio: 'inherit',
    },
  );
  return { version, revision, solc: sol.version, runs: sol.settings.optimizer.runs, results };
}
