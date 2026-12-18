import { Link } from 'react-router';
import data from './generated/counter.json';
import { Arrow } from './arrow';
import { Code } from './code';

import { ProofStack } from './proof-stack';

const bytes = (data.artifact.deployedBytecode.length - 2) / 2;
export default function Home() {
  return (
    <main className="wrap home">
      <title>Omegyu | Verified compilation from Lean to EVM bytecode</title>
      <meta
        name="description"
        content="Write smart contracts in Lean 4 and formally verify their behavior and gas bounds in the same language. Follow the compiler proof from source to EVM bytecode."
      />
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
            Prove what runs on the EVM.
          </div>
          <h1>
            Write contracts.
            <br /> Prove behavior <br />
            <em>and gas bounds.</em>
          </h1>
          <p>
            Write your contract and its proofs in Lean. Omegyu proves that compilation preserves the
            contract's behavior and verifies its <a href="#stage-5">EVM interpreter</a> against a
            formal model of Prague, the execution layer of Pectra.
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
          <span>Environment, external calls, and resources</span>
        </p>
      </ProofStack>
      <nav className="paths" aria-label="Guides">
        {[
          ['01', 'From Solidity', 'Read the same contract in Solidity and Lean.', 'from-solidity'],
          [
            '02',
            'Set resource limits',
            'Calculate gas, stack, and memory bounds by input size.',
            'resources',
          ],
          [
            '03',
            "Explore Omegyu's EVM",
            'Follow a call and see how the EVM calculates gas.',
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
          <div className="eyebrow">Worked example</div>
          <h2 id="counter-title">
            A counter in <em>{bytes} bytes.</em>
          </h2>
          <p>
            The getter must return the stored value and leave the state unchanged. Click{' '}
            <strong>Edit</strong>, replace <code>State.store.value.load</code> with{' '}
            <code>pure 0</code>, then click <strong>Check</strong>. Lean shows why the proof of{' '}
            <code>count_reads</code> fails.
          </p>
          <div className="sample-links">
            <Link to="/playground/?example=Counter">
              Run in playground <Arrow />
            </Link>
            <Link to="/docs/artifacts/">
              Inspect the bytecode <Arrow />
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
