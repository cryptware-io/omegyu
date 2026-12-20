import { Link } from 'react-router';
import data from './generated/counter.json';
import { Arrow } from './arrow';
import { Code } from './code';

import { ProofStack } from './proof-stack';

const bytes = (data.artifact.deployedBytecode.length - 2) / 2;
export default function Home() {
  return (
    <main className="wrap home">
      <ProofStack>
        <div className="intro">
          <div className="eyebrow">
            <svg width="21" height="24" viewBox="0 0 22 24" fill="none" aria-hidden="true">
              <path
                stroke="currentColor"
                strokeWidth="1.4"
                strokeLinejoin="round"
                strokeLinecap="round"
                d="m11 2 10 5-10 5L1 7l10-5Zm-10 10 10 5 10-5M1 17l10 5 10-5"
              />
            </svg>
            Verified EVM compiler for Lean 4
          </div>
          <h1>
            Write contracts.
            <br /> Prove behavior <br />
            <em>and gas bounds.</em>
          </h1>
          <p>
            Omegyu compiles Lean contracts to EVM bytecode. Under the compiler's assumptions,
            successful calls return the same data and make the same state changes as the Lean code.
            A separate proof covers Omegyu's <a href="#stage-6">EVM interpreter</a>.
          </p>
          <div className="actions">
            <Link className="primary" to="/docs/first-contract/">
              Write a contract <Arrow />
            </Link>
            <Link className="secondary" to="/playground/?example=Counter">
              <svg width="16" height="16" viewBox="0 0 16 16" fill="none" aria-hidden="true">
                <path
                  d="M3.5 2 14 8 3.5 14Z"
                  stroke="currentColor"
                  strokeWidth="1.5"
                  strokeLinejoin="round"
                />
              </svg>
              Open playground
            </Link>
          </div>
        </div>
        <p className="scope">
          <Link to="/docs/compiler/#what-the-caller-supplies">
            Proof assumptions
            <Arrow direction="external" />
          </Link>
          <span>Chain context, external calls, and resource limits</span>
        </p>
      </ProofStack>
      <nav className="paths" aria-label="Guides">
        {[
          [
            '01',
            'From Solidity',
            'Map Solidity function signatures and storage declarations to Lean.',
            'from-solidity',
          ],
          [
            '02',
            'Verify gas bounds',
            'Compare measured execution gas with the certified bound for each function.',
            'resources',
          ],
          [
            '03',
            'Trace a transaction',
            'Check the SSTORE cost on the first and second calls to increment().',
            'execution',
          ],
        ].map(([n, t, detail, slug]) => (
          <Link key={n} to={'/docs/' + slug + '/'}>
            <span className="mono">{n}</span>
            <strong>
              {t}
              <Arrow direction="external" />
            </strong>
            <span>{detail}</span>
          </Link>
        ))}
      </nav>
      <section className="sample" id="counter" aria-labelledby="counter-title" tabIndex={-1}>
        <div>
          <div className="eyebrow">Counter.lean / {bytes} runtime bytes</div>
          <h2 id="counter-title">
            Verify the <em>getter</em>
          </h2>
          <p>
            Click <strong>Edit</strong>, replace <code>State.store.value.load</code> with{' '}
            <code>pure 0</code>, then click <strong>Check</strong>. The getter still type-checks.
            The proof of <code>count_reads</code> fails because the stored value can be nonzero.
          </p>
          <div className="sample-links">
            <Link to="/playground/?example=Counter">
              Run in playground <Arrow />
            </Link>
            <Link to="/docs/artifacts/">
              Inspect the ABI and bytecode <Arrow />
            </Link>
          </div>
        </div>
        <div className="sample-contract">
          <Code text={data.source} name="Counter.lean" full={data.source} />
        </div>
      </section>
    </main>
  );
}
