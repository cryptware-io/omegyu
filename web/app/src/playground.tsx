import { useEffect, useRef, useState } from 'react';
import { usePageQuery } from './catalog';
import { Link } from 'react-router';
import { WorkspaceTitle } from './workspace-title';
import { Arrow } from './arrow';
import { examples, contracts, exercises, chapterPath } from './content/routes';
import { entries } from './artifact';
import { Panel } from './evm/panel';
import { useChain } from './evm/use-chain';
import { Workbench } from './workbench';
import sources from './generated/sources.json';
import assets from './generated/checker.json';
type Example = (typeof exercises)[number];
type Instance = {
  send: (msg: string) => Promise<void>;
  ports: { result: { subscribe: (fn: (value: string) => void) => void } };
  unmount: () => void;
};
const loader = '/runtime/app.js';
function Preview({ example }: { example: (typeof examples)[number] }) {
  const [value, input] = useState(String(example.value));
  const [result, setResult] = useState('Starting Lasm...');
  const valid = /^\d{1,12}$/.test(value);
  const port = useRef<HTMLDivElement>(null);
  const [instance, setInstance] = useState<Instance>();
  useEffect(() => {
    let disposed = false;
    let mounted: Instance | undefined;
    import(/* @vite-ignore */ new URL(loader, location.origin).href)
      .then(async (mod) => {
        if (disposed) return;
        const app: Instance = await mod.mount(port.current);
        if (disposed) {
          app.unmount();
          return;
        }
        mounted = app;
        app.ports.result.subscribe(setResult);
        setInstance(app);
      })
      .catch(() => {
        if (!disposed) setResult('Could not start Lasm. Reload to retry.');
      });
    return () => {
      disposed = true;
      mounted?.unmount();
    };
  }, []);
  useEffect(() => {
    if (!instance || !valid) return;
    instance
      .send(example.id + '/' + value)
      .catch(() => setResult('Unable to evaluate this input.'));
  }, [valid, value, example, instance]);
  return (
    <section className="preview">
      <div className="eyebrow">Published example / Lasm</div>
      <p>{example.description}</p>
      <label>
        {example.label}
        <input value={value} inputMode="numeric" onChange={(e) => input(e.target.value)} />
      </label>
      <div ref={port} />
      <output>{valid ? result : 'Enter up to 12 digits.'}</output>
    </section>
  );
}

export default function Playground() {
  const search = usePageQuery();
  const id = new URLSearchParams(search).get('example');
  return (
    <Workspace
      key={search}
      initial={exercises.find((e) => e.id === id) ?? contracts.find((x) => x.id === 'Counter')!}
    />
  );
}

function Workspace({ initial }: { initial: Example }) {
  const chain = useChain();
  const [example, select] = useState<Example>(initial);

  const deployable = entries(example.id).length > 0;
  return (
    <main className="wrap lab">
      <title>Lean playground | Omegyu</title>
      <header className="pg-title">
        <h1>
          <WorkspaceTitle name="Lean playground" />
        </h1>
        <nav aria-label="Playground">
          {deployable && (
            <a className="evm-jump" href="#local-evm">
              Deploy & interact <Arrow direction="down" />
            </a>
          )}
          <Link to={'guide' in example ? chapterPath(example.guide) : '/docs/proofs/'}>
            {'guide' in example ? 'Read the guide' : 'How to prove a law'} <Arrow />
          </Link>
        </nav>
      </header>
      <Workbench
        name={example.id}
        key={example.id}
        original={sources.snippets[example.id]}
        selector={
          <select
            aria-label="Example"
            disabled={chain.busy}
            value={example.id}
            onChange={(e) => select(exercises.find((x) => x.id === e.target.value)!)}
          >
            {(
              [
                ['Contracts', contracts.filter((x) => entries(x.id).length)],
                ['Proofs and exercises', contracts.filter((x) => !entries(x.id).length)],
                ['Small models', examples],
              ] as const
            ).map(([name, group]) => (
              <optgroup label={name} key={name}>
                {group.map((ex) => (
                  <option value={ex.id} key={ex.id}>
                    {ex.title}
                  </option>
                ))}
              </optgroup>
            ))}
          </select>
        }
        renderAside={(build, draft) =>
          deployable || build ? (
            <Panel build={build} draft={draft} chain={chain} hint={example.description} />
          ) : 'guide' in example ? (
            <section className="preview">
              <div className="eyebrow">Try {example.id}</div>
              <p>{example.description}</p>
              <Link className="textlink" to={chapterPath(example.guide)}>
                Read the guide
              </Link>
            </section>
          ) : (
            <Preview example={example} key={example.id} />
          )
        }
      />
      <p className="helper">
        {deployable ? (
          <>
            Click <strong>Build</strong> to generate bytecode, the ABI, and Keccak-256 hashes.{' '}
          </>
        ) : 'guide' in example ? (
          <>
            Click <strong>Check</strong> to verify the file against its published imports.{' '}
          </>
        ) : (
          <>
            Lasm runs the published model with your input. Click <strong>Check</strong> to verify
            your edits.{' '}
          </>
        )}
        Your browser saves a separate draft for each file.
      </p>
      <p className="helper">
        {deployable && (
          <>
            The <a href="https://github.com/wighawag/revm-wasm">revm-wasm</a> sandbox runs locally
            without a wallet. Each sender starts with 10,000 test ETH. You can call any contract you
            deploy in this tab.{' '}
          </>
        )}
        For Lean, use a desktop browser. The first download for the{' '}
        <a href="https://github.com/cauli/lean4/tree/wasm-v4.35.0">
          Lean {assets.version} browser compiler
        </a>{' '}
        and <Link to="/artifacts/?file=imports.txt">published modules</Link> is about{' '}
        {Math.ceil(assets.bytes / 1e6)} MB. The browser can reuse it across files and visits.
        Warnings fail the check.{' '}
        <Link to="/docs/first-contract/#compile-the-file">Check your release locally</Link> with
        Lean {sources.toolchain}.
      </p>
    </main>
  );
}
