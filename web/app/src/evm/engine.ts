import {
  Interface,
  ParamType,
  FunctionFragment,
  concat,
  getAddress,
  hexlify,
  keccak256,
  type Result,
} from 'ethers';
import type { Log } from 'revm-wasm';
import type { Chain } from './chain';
import {
  actions,
  readOnly,
  users,
  type Artifact,
  type Call,
  type Receipt,
  type Response,
} from './model';

function problem(e: unknown) {
  if (e && typeof e === 'object' && 'shortMessage' in e) return String(e.shortMessage);
  return e instanceof Error ? e.message : String(e);
}

function parse(p: ParamType, value: unknown): unknown {
  if (p.isArray() || p.isTuple()) {
    if (!Array.isArray(value)) throw new Error('Use a JSON array for ' + p.format('sighash') + '.');
    if (p.isArray()) return value.map((x) => parse(p.arrayChildren, x));
    if (value.length !== p.components.length)
      throw new Error('Expected ' + p.components.length + ' tuple fields.');
    return p.components.map((c, i) => parse(c, value[i]));
  }
  if (p.type === 'bool') {
    if (value === 'true' || value === true) return true;
    if (value === 'false' || value === false) return false;
    throw new Error('Enter true or false.');
  }
  if (/^u?int/.test(p.type)) {
    if (typeof value === 'number' && Number.isSafeInteger(value)) return value;
    if (typeof value !== 'string' || !/^(?:-?\d+|0x[0-9a-fA-F]+)$/.test(value))
      throw new Error('Enter an integer. Quote large numbers in JSON to keep every digit.');
    return BigInt(value);
  }
  if (typeof value !== 'string') throw new Error('Enter ' + p.type + ' as a string.');
  return p.type === 'address' ? getAddress(value) : value;
}

function argument(p: ParamType, input: string) {
  if (p.type === 'string') return input;
  const s = input.trim();
  return parse(p, p.isArray() || p.isTuple() ? JSON.parse(s) : s);
}

const format = (v: unknown): string =>
  Array.isArray(v)
    ? '[' + v.map(format).join(', ') + ']'
    : typeof v === 'object' && v && 'hash' in v
      ? String(v.hash)
      : String(v);
const describe = (values: Result) => values.map(format).join(', ');

function event(log: Log, contracts: Map<string, Artifact>) {
  const address = getAddress(hexlify(log.address));
  const image = contracts.get(address);
  const topics = log.topics.map((t) => hexlify(t));
  const data = hexlify(log.data);
  if (image) {
    try {
      const parsed = new Interface(image.abi).parseLog({ topics, data });
      if (parsed)
        return (
          image.contractName + '.' + parsed.name + '(' + describe(parsed.args) + ') / ' + address
        );
    } catch {
      /* Preserve unrecognized events verbatim. */
    }
  }
  return [address, ...topics, data].join(' / ');
}

function decode(api: Interface, fn: FunctionFragment | undefined, raw: string, receipt: Receipt) {
  if (receipt.status === 'revert') {
    const error = api.parseError(raw);
    if (error) return error.name + '(' + describe(error.args) + ')';
  }
  if (receipt.status === 'success' && fn) return describe(api.decodeFunctionResult(fn, raw));
  return raw === '0x' ? '' : raw;
}

/** The VM and the ABI of each deployed instance live together for a single tab.
 * All input validation happens before the transaction can mutate the store. */
export function session(chain: Chain) {
  const contracts = new Map<string, Artifact>();
  let next = 1n;
  return (req: Call): Response => {
    const { target, sender } = req;
    if (!users.some((u) => u.address === sender)) return { error: 'Choose a local sender.' };
    const image = 'create' in target ? target.create : contracts.get(target.address);
    if (!image) return { error: 'Select a deployed instance.' };
    const entry =
      'index' in target
        ? actions(image.abi)[target.index]
        : image.abi.find((x) => x.type === 'constructor');
    if (!entry) return { error: 'Select a method.' };
    const api = new Interface(image.abi);
    const fn = entry.type === 'function' ? FunctionFragment.from(entry) : undefined;
    const read = readOnly(entry);
    let data: string, value: bigint, timestamp: bigint;
    try {
      if (!/^\d+$/.test(req.timestamp)) throw new Error('Enter a block time in whole seconds.');
      timestamp = BigInt(req.timestamp);
      if (timestamp < next || timestamp >= (1n << 64n) - 1n)
        throw new Error('Use a block time of at least ' + next + ' within the 64-bit range.');
      if (!/^\d+$/.test(req.value)) throw new Error('Enter a whole amount in wei.');
      value = BigInt(req.value);
      if (value > chain.balance(sender)) throw new Error('This account has insufficient ether.');
      if (value && entry.stateMutability !== 'payable')
        throw new Error('This method cannot receive ether.');
      const args = (entry.inputs ?? []).map((input, i) => {
        try {
          return argument(ParamType.from(input), req.inputs[i] ?? '');
        } catch (e) {
          throw new Error((input.name || 'Argument ' + (i + 1)) + ': ' + problem(e), { cause: e });
        }
      });
      data =
        'create' in target
          ? concat([image.bytecode, api.encodeDeploy(args)])
          : fn
            ? api.encodeFunctionData(fn, args)
            : entry.type === 'fallback'
              ? hexlify(req.inputs[0] || '0x')
              : '0x';
    } catch (e) {
      return { error: problem(e) };
    }

    const { result, address } = chain.run({
      from: sender,
      ...('address' in target ? { to: target.address } : {}),
      data,
      read,
      timestamp,
      value,
    });
    if (!read && result.status !== 'validation-error') next = timestamp + 1n;
    const deployed = result.success && 'create' in target;
    if (deployed) contracts.set(address, image);
    const raw = hexlify(result.returnData);
    const receipt: Receipt = {
      creation: 'create' in target,
      sender,
      status: result.status,
      address,
      time: timestamp.toString(),
      next: next.toString(),
      text:
        entry.name ?? (entry.type === 'constructor' ? 'Deploy ' + image.contractName : entry.type),
      gas: result.gasUsed,
      spent: result.totalGasSpent,
      data,
      logs: (result.logs ?? []).map((l) => event(l, contracts)),
      output: result.error ?? (raw === '0x' ? '' : raw),
    };
    if (deployed) receipt.output = 'Runtime hash ' + keccak256(raw);
    else if (!result.error) {
      try {
        receipt.output = decode(api, fn, raw, receipt);
      } catch {
        /* Even malformed ABI output cannot undo a committed transaction. */
      }
    }
    return { receipt };
  };
}
