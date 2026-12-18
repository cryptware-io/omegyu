import { readFileSync } from 'node:fs';
import { expect, test } from 'vitest';
import { wasmUrl } from 'revm-wasm/wasm-url';
import { openChain } from '../../src/evm/chain';
import { session } from '../../src/evm/engine';
import { users, type Call, type Response } from '../../src/evm/model';
import { published } from '../../src/generated/contracts.json';

async function start(name: keyof typeof published) {
  const run = session(
    await openChain(
      Uint8Array.from(readFileSync(wasmUrl)),
      users.map((u) => u.address),
    ),
  );
  const sender = users[0].address;
  const defaults = { inputs: [], sender, timestamp: '1', value: '0' };
  const creation = run({ ...defaults, target: { create: published[name].artifact } });
  const { address } = success(creation);
  return (index: number, inputs: string[], override: Partial<Call> = {}) =>
    run({ ...defaults, timestamp: '2', inputs, target: { address, index }, ...override });
}
function success(r: Response) {
  if (!('receipt' in r)) throw new Error(JSON.stringify(r));
  expect(r.receipt.status).toBe('success');
  return r.receipt;
}

test('local EVM encodes arrays without losing an integer and rejects a stale timestamp', async () => {
  const call = await start('Tests.Gas.Loops.contract');
  expect(call(1, ['[9007199254740993]'])).toMatchObject({
    error: expect.stringContaining('Quote'),
  });
  expect(call(1, ['[]'], { timestamp: '1' })).toMatchObject({
    error: expect.stringContaining('at least 2'),
  });
  const result = success(call(1, ['[1,"9007199254740993",2]']));
  expect(result.output).toBe('9007199254740996');
  expect(result.next).toBe('2');
});

test('local EVM commits receive, simulates reads and rolls back a rejected withdrawal', async () => {
  const call = await start('Examples.Wrapped.contract');
  expect(success(call(4, [], { value: '67' })).logs[0]).toMatch(/Wrapped\.Deposit/);
  expect(call(3, ['68'], { timestamp: '3' })).toMatchObject({
    receipt: { status: 'revert', next: '4' },
  });
  expect(success(call(0, [users[0].address], { timestamp: '4' })).output).toBe('67');
  expect(success(call(3, ['67'], { timestamp: '4' })).logs[0]).toMatch(/Wrapped\.Withdrawal/);
  expect(success(call(0, [users[0].address], { timestamp: '5' })).output).toBe('0');
});
