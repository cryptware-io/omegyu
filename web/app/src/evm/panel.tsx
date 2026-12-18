import { useState, type FormEvent } from 'react';
import { parameters, sampleInputs, type Build, type Entry, type Param } from '../artifact';
import { Copy } from '../copy';
import { actions, readOnly, users, type Receipt } from './model';
import type { useChain, Instance } from './use-chain';
import './panel.css';

const short = (a: string) => a.slice(0, 6) + '...' + a.slice(-4);
const number = (n: bigint) => n.toLocaleString('en-US');
// A tuple's full signature can span several screens. Retain the types
// for overloaded methods and show the complete signature in the ABI table.
function methodLabel(method: Entry, methods: Entry[]) {
  const inputs = method.inputs ?? [];
  const args =
    inputs.some((arg) => arg.components) &&
    !methods.some((other) => other !== method && other.name === method.name)
      ? inputs.map((arg) => arg.name || arg.type).join(', ')
      : parameters(inputs);
  return (method.name || method.type) + '(' + args + ')';
}

const constructorLabels: Record<string, string[]> = {
  Token: ['Initial supply'],
  ManagedToken: ['Owner', 'Initial supply'],
  Escrow: ['Token', 'Seller', 'Expiry in seconds'],
  TokenReader: ['Default token'],
  Vault: ['Asset'],
  Airdrop: ['Token', 'Merkle root'],
  ManagedLimit: ['Authority'],
  LimitRequests: ['Authority'],
  Pool: ['Pair'],
  Lending: ['Market'],
  Quorum: ['Council nodes'],
  Verifier: ['Verification key'],
};

function Address({ name, instances }: { name: string; instances: Instance[] }) {
  const [custom, set] = useState(false);
  return (
    <>
      <select
        name={custom ? undefined : name}
        defaultValue=""
        required
        onChange={(e) => set(e.target.value === 'custom')}
      >
        <option value="" disabled>
          Choose an address
        </option>
        {instances.map(({ image, address }) => (
          <option key={address} value={address}>
            {image.contractName} / {short(address)}
          </option>
        ))}
        {users.map((u) => (
          <option key={u.name} value={u.address}>
            {u.name} / {short(u.address)}
          </option>
        ))}
        <option value="custom">Enter address...</option>
      </select>
      {custom && (
        <input
          name={name}
          aria-label="Custom address"
          placeholder="0x..."
          spellCheck={false}
          required
        />
      )}
    </>
  );
}

function Argument({
  name,
  param,
  label,
  sample,
  instances,
}: {
  name: string;
  param: Param;
  label: string;
  sample: string | undefined;
  instances: Instance[];
}) {
  const t = param.type;
  const [changed, setChanged] = useState(false);
  const group = t.startsWith('tuple') || t.endsWith(']');
  const compact = sample && sample.length >= 80;
  const field = (
    <label>
      <span>
        {label} <code>{t}</code>
      </span>
      {t === 'address' ? (
        <Address name={name} instances={instances} />
      ) : t === 'bool' ? (
        <select name={name}>
          <option>false</option>
          <option>true</option>
        </select>
      ) : group ? (
        <>
          {param.components && <small>{parameters(param.components)}</small>}
          <textarea
            name={name}
            defaultValue={sample}
            rows={compact ? 5 : 2}
            onChange={sample ? (e) => setChanged(e.target.value !== sample) : undefined}
            required
            placeholder="JSON array / quote large integers"
            spellCheck={false}
          />
        </>
      ) : (
        <input
          name={name}
          required={t !== 'string'}
          spellCheck={false}
          autoComplete="off"
          inputMode={t.startsWith('uint') ? 'numeric' : 'text'}
          placeholder={t.startsWith('bytes') ? '0x...' : t.includes('int') ? 'Whole units' : t}
        />
      )}
    </label>
  );
  if (!compact || !group) return field;
  return (
    <details
      className="evm-sample"
      onInvalid={(event) => {
        event.currentTarget.open = true;
      }}
    >
      <summary>
        {label} / {changed ? 'Custom JSON' : 'Edit sample JSON'}
      </summary>
      {field}
    </details>
  );
}

function Result({ item }: { item: Receipt }) {
  const names = {
    success: 'Success',
    revert: 'Reverted',
    halt: 'Halted',
    'validation-error': 'Rejected',
  };
  const ok = item.status === 'success';
  const creation = ok && item.creation;
  return (
    <div className={'evm-result ' + (ok ? 'passed' : 'rejected')}>
      <div className="evm-row">
        <strong>
          {item.text} / {names[item.status]}
        </strong>
        <span>{number(item.gas)} gas</span>
      </div>
      {item.output && !creation && <output>{item.output}</output>}
      <details>
        <summary>
          Receipt
          {item.logs.length > 0
            ? ' / ' + item.logs.length + (item.logs.length === 1 ? ' event' : ' events')
            : ''}
        </summary>
        <p>
          Time {item.time} s / {number(item.spent)} gas before refunds
        </p>
        <code>From {item.sender}</code>
        {(!item.creation || ok) && (
          <code>
            {item.creation ? 'Created' : 'To'} {item.address}
          </code>
        )}
        {creation && <code>{item.output}</code>}
        {item.logs.map((log, i) => (
          <code key={i}>{log}</code>
        ))}
        <p>{item.creation ? 'Init code' : 'Input data'}</p>
        <code className="evm-raw">{item.data}</code>
      </details>
    </div>
  );
}

function BlockTime({ next }: { next: string }) {
  const [time, setTime] = useState(next);
  return (
    <details className="evm-clock">
      <summary>Block time / {time || '?'} s</summary>
      <label>
        Time in seconds
        <input
          name="time"
          value={time}
          onChange={(e) => setTime(e.target.value)}
          inputMode="numeric"
        />
      </label>
      <small>
        Use {next} or later. Transactions advance the clock by one second. Reads leave it unchanged.
      </small>
    </details>
  );
}

type Props = {
  chain: ReturnType<typeof useChain>;
  build: Build | undefined;
  draft: boolean;
  hint: string;
};

export function Panel({ chain, build, draft, hint }: Props) {
  const { instances, sender, setSender, busy, failure } = chain;
  const [address, select] = useState('');
  const [index, method] = useState(0);
  const [receipt, show] = useState<Receipt>();
  const [error, warn] = useState('');
  const [confirm, ask] = useState(false);
  const instance = instances.find((i) => i.address === address);
  const image = instance?.image ?? build?.artifact;
  const methods = actions(image?.abi ?? []);
  const entry = instance ? methods[index] : image?.abi.find((e) => e.type === 'constructor');
  const args: Param[] =
    entry?.type === 'fallback' ? [{ type: 'bytes', name: 'Calldata' }] : (entry?.inputs ?? []);
  const labels =
    (!instance && image && !draft ? constructorLabels[image.contractName] : undefined) ?? [];
  const sample = instance
    ? sampleInputs.get(instance.creationHash + '/' + index)
    : build && sampleInputs.get(build.creationHash);
  const origin = draft ? 'Draft' : 'Published';
  const fresh = 'New ' + (build?.artifact.contractName ?? 'deployment');
  function choose(a: string) {
    select(a);
    method(0);
    warn('');
    show(undefined);
    ask(false);
  }
  function run(e: FormEvent<HTMLFormElement>) {
    e.preventDefault();
    if (!image || !entry || busy) return;
    const form = new FormData(e.currentTarget);
    warn('');
    show(undefined);
    chain.submit(
      {
        target: instance ? { address, index } : { create: image },
        timestamp: String(form.get('time')),
        sender,
        inputs: args.map((_, i) => String(form.get('arg' + i) ?? '')),
        value: String(form.get('wei') || '0'),
      },
      { draft, creationHash: build?.creationHash },
      (reply) => {
        if ('receipt' in reply) {
          const item = reply.receipt;
          if (!instance && item.status === 'success') choose(item.address);
          show(item);
        }
        if ('error' in reply) warn(reply.error);
      },
    );
  }
  return (
    <section className="evm" id="local-evm" aria-label="Local EVM" tabIndex={-1}>
      <div className="evm-row evm-heading">
        <h2>
          <svg
            width="21"
            height="21"
            viewBox="0 0 24 24"
            fill="none"
            stroke="currentColor"
            strokeWidth="1.6"
            strokeLinejoin="round"
            aria-hidden="true"
          >
            <path d="m12 2 9 5v10l-9 5-9-5V7zm0 10L3 7m9 5 9-5m-9 5v10" />
          </svg>
          Local EVM <span>Prague</span>
        </h2>
        {(instances.length > 0 || failure) && !confirm && (
          <button className="textlink" disabled={busy} onClick={() => ask(true)}>
            Clear chain
          </button>
        )}
      </div>
      {confirm && (
        <div className="evm-row evm-confirm">
          Delete all deployments?
          <button
            onClick={() => {
              chain.clear();
              choose('');
            }}
          >
            Delete
          </button>
          <button onClick={() => ask(false)}>Cancel</button>
        </div>
      )}
      {failure && <p role="alert">{failure}</p>}
      {instance && draft && build && build.artifact !== image && (
        <button className="textlink evm-new" onClick={() => choose('')}>
          Deploy the new draft
        </button>
      )}
      {sample && <p className="evm-policy">{hint}</p>}
      <fieldset disabled={busy || !!failure || confirm}>
        {instances.length > 0 ? (
          <div className="evm-row">
            <label className="evm-sender">
              <span>To</span>
              <select
                value={address}
                aria-label="Contract instance"
                onChange={(e) => choose(e.target.value)}
              >
                <option value="">{fresh}</option>
                {instances.map((i) => (
                  <option key={i.address} value={i.address}>
                    {i.image.contractName} / {short(i.address)}
                    {i.draft ? ' / Draft' : ''}
                  </option>
                ))}
              </select>
            </label>
            {instance && <Copy compact label="Copy address" value={address} />}
          </div>
        ) : (
          <p>Test ether only. Reload to clear the chain.</p>
        )}
        {image && entry ? (
          <>
            <div className="evm-row">
              <label className="evm-sender">
                <span>From</span>
                <select
                  value={sender}
                  aria-label="Sender"
                  onChange={(e) => setSender(e.target.value)}
                >
                  {users.map((u) => (
                    <option value={u.address} key={u.name}>
                      {u.name} / {short(u.address)}
                    </option>
                  ))}
                </select>
              </label>
              <Copy compact label="Copy sender" value={sender} />
            </div>
            {instance && (
              <label>
                Method
                <select
                  aria-label="Method"
                  value={index}
                  onChange={(e) => {
                    method(Number(e.target.value));
                    warn('');
                  }}
                >
                  {methods.map((m, i) => (
                    <option value={i} key={i}>
                      {methodLabel(m, methods)}
                      {readOnly(m)
                        ? ' / view'
                        : m.stateMutability === 'payable'
                          ? ' / payable'
                          : ''}
                    </option>
                  ))}
                </select>
              </label>
            )}
            <form onSubmit={run} key={address || build?.creationHash}>
              <div className="evm-fields" key={index}>
                {args.map((p, i) => (
                  <Argument
                    key={i}
                    name={'arg' + i}
                    param={p}
                    sample={sample?.[i]}
                    label={p.name || labels[i] || 'Argument ' + (i + 1)}
                    instances={instances}
                  />
                ))}
                {entry.stateMutability === 'payable' && (
                  <label>
                    Value in wei
                    <input name="wei" inputMode="numeric" defaultValue="0" />
                  </label>
                )}
              </div>
              <BlockTime next={chain.time} key={chain.time} />
              <div className="evm-row">
                <button className="primary" type="submit">
                  <svg
                    width="16"
                    height="16"
                    viewBox="0 0 20 20"
                    fill="none"
                    stroke="currentColor"
                    strokeWidth="1.7"
                    strokeLinejoin="round"
                    aria-hidden="true"
                  >
                    <path d="M5 3l11 7-11 7Z" />
                  </svg>
                  {busy
                    ? 'Running...'
                    : !instance
                      ? 'Deploy ' + image.contractName
                      : readOnly(entry)
                        ? 'Read'
                        : 'Send'}
                </button>
                {!instance && <span>{origin} build</span>}
              </div>
            </form>
          </>
        ) : (
          <p>
            {instance
              ? 'No callable methods.'
              : 'Click Build to compile this draft before deploying it.'}
          </p>
        )}
      </fieldset>
      <div aria-live="polite">
        {error && <p role="alert">{error}</p>}
        {receipt && <Result item={receipt} />}
      </div>
      {!sample && !instance && !error && !receipt && !draft && build && (
        <p className="evm-hint">{hint}</p>
      )}
    </section>
  );
}
