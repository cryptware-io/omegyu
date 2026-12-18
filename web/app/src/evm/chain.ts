import { getAddress, getBytes, getCreateAddress, hexlify } from 'ethers';
import { createRevm, KECCAK_EMPTY, MemoryStore, type WasmSource } from 'revm-wasm';

export type Request = {
  from: string;
  to?: string;
  data: string;
  value?: bigint;
  read?: boolean;
  timestamp: bigint;
  gasLimit?: bigint;
};

/** An isolated Prague state. Only successful creations and committed
 * transactions change contract state. Failed transactions still pay gas. */
export async function openChain(wasm: WasmSource, senders: readonly string[]) {
  const state = new MemoryStore();
  for (const sender of senders) {
    state.setAccount(getBytes(getAddress(sender)), {
      nonce: 0n,
      balance: 10_000n * 10n ** 18n,
      codeHash: KECCAK_EMPTY,
    });
  }
  const evm = await createRevm({ wasm, spec: 'PRAGUE', chainId: 31337n, state });
  const account = (address: string) => state.getAccount(getBytes(getAddress(address)));
  return {
    version: evm.revmVersion,
    revision: evm.revmRevision,
    balance: (address: string) => account(address)?.balance ?? 0n,
    code(address: string) {
      const a = account(address);
      return a && state.getCode(a.codeHash);
    },
    run({ from, to, data, value = 0n, timestamp, read = false, gasLimit = 10_000_000n }: Request) {
      const nonce = account(from)?.nonce ?? 0n;
      const tx = {
        from: getBytes(getAddress(from)),
        data: getBytes(data),
        nonce,
        gasLimit,
        value,
        gasPrice: 2_000_000_000n,
        block: { number: timestamp, timestamp, gasLimit: 30_000_000n, baseFeePerGas: 0n },
      };
      if (!to) {
        if (read) throw new Error('A read requires a deployed contract.');
        const result = evm.create(tx);
        const address = getCreateAddress({ from, nonce });
        if (
          result.success &&
          !result.stateChanges?.some(
            (change) => change.created && getAddress(hexlify(change.address)) === address,
          )
        )
          throw new Error('The VM did not return the created account.');
        return { result, address };
      }
      const call = { ...tx, to: getBytes(getAddress(to)) };
      return { result: read ? evm.call(call) : evm.transact(call), address: getAddress(to) };
    },
  };
}

export type Chain = Awaited<ReturnType<typeof openChain>>;
