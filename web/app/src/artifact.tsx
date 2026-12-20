import { memo, useEffect, useState } from 'react';
import { Link } from 'react-router';
import { filePath } from './catalog';
import { buildSummary } from './build-summary';
import catalog from './generated/declarations.json';
import { Copy } from './copy';
import { Snippet } from './snippet';

export type Param = { type: string; name?: string; indexed?: boolean; components?: Param[] };
export type Entry = {
  type: string;
  name?: string;
  stateMutability?: string;
  inputs?: Param[];
  outputs?: Param[];
};
type Bound = {
  scope: string;
  kind?: string;
  gas?: string;
  stackWords?: string;
  memoryWords?: string;
  aboveBlockLimit?: boolean;
  byReply?: ReplyPrice;
};
type Resources = {
  fork: string;
  analysisDepth: number;
  creation: Bound;
  routes: { route: string; bound: Bound }[];
};
export type Build = {
  artifact: {
    contractName: string;
    bytecode: string;
    deployedBytecode: string;
    abi: Entry[];
    resources: Resources;
    immutableLayout?: { length: number };
  };
  selectors: string[];
  creationHash: string;
  runtimeHash: string;
};
const builds = import.meta.glob<Build>('./generated/builds/*.json', { import: 'default' });

export function usePublication(name?: string) {
  const [loaded, set] = useState<{ name: string; build: Build | null }>();
  useEffect(() => {
    if (!name) return;
    let current = true;
    const load = builds['./generated/builds/' + name + '.json']!;
    void load().then(
      (build) => {
        if (current) set({ name, build });
      },
      () => {
        if (current) set({ name, build: null });
      },
    );
    return () => {
      current = false;
    };
  }, [name]);
  // Changing the selected declaration must never expose the previous bytecode.
  return loaded && loaded.name === name ? loaded.build : undefined;
}

export const sampleInputs = new Map<string, string[]>(Object.entries(catalog.samples));
export const summaries = new Map(Object.entries(catalog.summaries));
const declarations: Record<string, string[]> = catalog.entries;
export function entries(name: string) {
  const modules: Record<string, string> = catalog.modules;
  const id = Object.hasOwn(modules, name) ? modules[name]! : name;
  return Object.hasOwn(declarations, id) ? declarations[id]! : [];
}
export function parameters(params: Param[] = []): string {
  return params
    .map(({ type, components, name, indexed }) =>
      [
        components ? type.replace('tuple', '(' + parameters(components) + ')') : type,
        indexed ? 'indexed' : '',
        name,
      ]
        .filter(Boolean)
        .join(' '),
    )
    .join(', ');
}
function Interface({ build }: { build: Build }) {
  const functions = build.artifact.abi.filter((entry) => entry.type === 'function');
  return (
    <table className="abi-table">
      <thead>
        <tr>
          <th>Selector or kind</th>
          <th>Interface</th>
        </tr>
      </thead>
      <tbody>
        {build.artifact.abi.map(({ type, name, stateMutability, inputs, outputs }, i) => (
          <tr key={i}>
            <td>
              {type === 'function'
                ? build.selectors[functions.indexOf(build.artifact.abi[i]!)]
                : type}
            </td>
            <td>
              <strong>{name || type}</strong>({parameters(inputs)})
              {stateMutability && stateMutability !== 'nonpayable' ? ' ' + stateMutability : ''}
              {outputs?.length ? ' returns (' + parameters(outputs) + ')' : ''}
            </td>
          </tr>
        ))}
      </tbody>
    </table>
  );
}
function Data({ name, value, hash }: { name: string; value: string; hash?: string }) {
  const [open, setOpen] = useState(false);
  return (
    <details className="byte-data" onToggle={(event) => setOpen(event.currentTarget.open)}>
      <summary>
        {name}
        {hash ? ' (' + ((value.length - 2) / 2).toLocaleString('en-US') + ' bytes)' : ''}
      </summary>
      {hash && (
        <div>
          <span>Keccak-256</span>
          <code>{hash}</code>
          <Copy value={hash} label="Copy hash" />
        </div>
      )}
      <Snippet
        layout="output"
        open={open}
        name={name}
        language={hash ? 'ir' : 'json'}
        text={value}
      />
      <Copy value={value} label={hash ? 'Copy bytes' : 'Copy ABI'} />
    </details>
  );
}
const display = (n?: string) =>
  n &&
  (n.length <= 16 ? (
    BigInt(n).toLocaleString('en-US')
  ) : (
    <details>
      <summary>
        {n[0]}.{n.slice(1, 4)}... x 10<sup>{n.length - 1}</sup>
      </summary>
      <code>{n}</code>
    </details>
  ));
type ReplyPrice = { fixed: string; rate: string; memory: string; offset: string };

// The certificate uses decimal strings. Never round an EVM word through a JS number.
function quote(p: ReplyPrice, words: bigint) {
  const end = BigInt(p.offset) + words;
  const m = BigInt(p.memory) > end ? BigInt(p.memory) : end;
  const gas = BigInt(p.fixed) + BigInt(p.rate) * words + 3n * m + (m * m) / 512n;
  return { gas, memory: m };
}

function schedule(bound: Bound, fork: string) {
  if (fork !== 'prague' || !bound.aboveBlockLimit || !bound.byReply) return;
  // A reply bound cannot repair e.g. a still-unbounded calldata length.
  if (quote(bound.byReply, 0n).gas < 2n ** 63n) return bound.byReply;
}

function ResourceTable({ resources }: { resources: Resources }) {
  const [bytes, setBytes] = useState('');
  const rows = [{ route: 'Creation', bound: resources.creation }, ...resources.routes].map(
    (row) => ({ ...row, price: schedule(row.bound, resources.fork) }),
  );
  const variable = rows.some((row) => row.price);
  const valid = /^\d{1,78}$/.test(bytes) && BigInt(bytes) < 2n ** 256n;
  const r = valid ? (BigInt(bytes) + 31n) / 32n : null;
  return (
    <details className="contract-interface bounds">
      <summary>Resource certificate / {resources.fork}</summary>
      <p>
        Gas covers execution before refunds and code deposit at creation. Add transaction overhead
        separately. Stack and memory use 32-byte words.
      </p>
      {variable && (
        <div className="reply-price">
          <div>
            <label>
              Largest reply
              <input
                inputMode="numeric"
                value={bytes}
                placeholder="e.g. 32"
                aria-invalid={!!bytes && !valid}
                onChange={(event) => setBytes(event.currentTarget.value.trim())}
              />
              bytes
            </label>
            <output aria-live="polite" className={bytes ? 'reply-value' : undefined}>
              {r !== null
                ? 'r = ' + r.toLocaleString('en-US') + (r === 1n ? ' word' : ' words')
                : bytes
                  ? 'Enter a whole number of bytes that fits in a word.'
                  : 'Try a size to calculate the bounds.'}
            </output>
            {bytes && (
              <button type="button" onClick={() => setBytes('')}>
                Clear
              </button>
            )}
          </div>
          <p>
            Assume each reply fits in <var>r</var> words, including reverts. Round up partial words.
            Memory costs{' '}
            <var>
              M(m) = 3m + floor(m<sup>2</sup>/512)
            </var>{' '}
            for <var>m</var> words.
          </p>
        </div>
      )}
      <table className="resource-table">
        <thead>
          <tr>
            <th>Route</th>
            <th>Gas</th>
            <th>Stack</th>
            <th>Memory{variable && ' (m)'}</th>
          </tr>
        </thead>
        <tbody>
          {rows.map(({ route, bound, price }, i) => {
            const value = price && r !== null ? quote(price, r) : null;
            return (
              <tr key={i}>
                <td>{route}</td>
                {price ? (
                  <>
                    <td>
                      {value ? (
                        display(String(value.gas))
                      ) : (
                        <>
                          {display(price.fixed)}
                          {price.rate !== '0' && ' + ' + price.rate + 'r'} + M(m)
                        </>
                      )}
                      <strong> + calls</strong>
                    </td>
                    <td>{display(bound.stackWords)}</td>
                    <td>
                      {value
                        ? display(String(value.memory))
                        : `max(${price.memory}, ${price.offset === '0' ? '' : price.offset + ' + '}r)`}
                    </td>
                  </>
                ) : bound.scope !== 'uniform' ? (
                  <td colSpan={3}>Per transaction</td>
                ) : bound.aboveBlockLimit ? (
                  <>
                    <td>Estimate too loose</td>
                    <td>{display(bound.stackWords)}</td>
                    <td>
                      {BigInt(bound.memoryWords!) < 2n ** 63n
                        ? display(bound.memoryWords)
                        : 'See JSON'}
                    </td>
                  </>
                ) : (
                  <>
                    <td>
                      {display(bound.gas)}
                      {bound.kind === 'plusCalls' && <strong> + calls</strong>}
                    </td>
                    <td>{display(bound.stackWords)}</td>
                    <td>{display(bound.memoryWords)}</td>
                  </>
                )}
              </tr>
            );
          })}
        </tbody>
      </table>
      <p>
        {rows.some((row) => row.price || row.bound.kind === 'plusCalls') &&
          'Add actual child gas once, including descendants. '}
        {rows.some((row) => row.bound.scope !== 'uniform') &&
          '"Per transaction" requires concrete inputs and state. '}
        {rows.some((row) => !row.price && row.bound.aboveBlockLimit) &&
          'The uniform estimate exceeds the block ceiling. This alone cannot tell you what a call costs. '}
        <a href="/docs/resources/">How to read a certificate</a>
      </p>
    </details>
  );
}

export const BuildOutput = memo(function BuildOutput({
  built,
  draft,
  publication,
}: {
  built: Build | null | undefined;
  draft: boolean;
  publication: string | undefined;
}) {
  const summary = built ? buildSummary(built) : publication && summaries.get(publication);
  if (!summary) return null;
  return (
    <details className="build-result" open={draft} aria-busy={built === undefined}>
      <summary>
        <span>{draft ? 'Draft build' : 'Published build'}</span>
        <strong>{summary.name}</strong>
        <span>Runtime {summary.runtime} bytes</span>
        <span>Creation {summary.creation} bytes</span>
      </summary>
      <BuildDetails built={built} draft={draft} />
    </details>
  );
});

function BuildDetails({ built, draft }: { built: Build | null | undefined; draft: boolean }) {
  if (built === null)
    return <p role="alert">Unable to load the published build. Reload to retry.</p>;
  if (!built) return <p>Loading build details...</p>;
  const { artifact: a } = built;
  return (
    <>
      <div className="result-heading">
        {!draft && <Link to={filePath(a.contractName + '.json')}>Inspect JSON</Link>}
        <a
          download={a.contractName + '.json'}
          href={
            'data:application/json;charset=utf-8,' + encodeURIComponent(JSON.stringify(a, null, 2))
          }
        >
          Download JSON
        </a>
      </div>
      <div className="digest">
        Runtime Keccak-256 <Copy value={built.runtimeHash} label="Copy hash" />
        <code>{built.runtimeHash}</code>
      </div>
      {a.immutableLayout && (
        <p>
          The runtime template reserves {a.immutableLayout.length} zero bytes for immutable values.
          Deployment fills those bytes and can change the hash.
        </p>
      )}
      <details className="contract-interface" open={a.abi.length <= 7}>
        <summary>
          Interface ({built.selectors.length}{' '}
          {built.selectors.length === 1 ? 'function' : 'functions'})
        </summary>
        <Interface build={built} />
      </details>
      <ResourceTable key={built.runtimeHash} resources={a.resources} />
      <Data name="ABI" value={JSON.stringify(a.abi, null, 2)} />
      <Data
        name={a.immutableLayout ? 'Runtime template' : 'Runtime bytecode'}
        value={a.deployedBytecode}
        hash={built.runtimeHash}
      />
      <Data name="Creation bytecode" value={a.bytecode} hash={built.creationHash} />
    </>
  );
}
