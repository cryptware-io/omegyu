import { Link } from 'react-router';
import { filePath } from '../catalog';
import { Payment } from '../experiments';
import { Terminal } from '../code';
import benchmark from '../generated/benchmark.json';
import { Listing, topic } from './topic';
import { solidity } from './parallel';

export const Solidity = [
  topic(
    'Separate terms from state',
    <>
      <p>
        Alice deposits 100 tokens in escrow to pay Bob. Before the deadline at timestamp 100, only
        Alice can release the tokens to Bob. At or after the deadline, anyone can trigger a refund
        to Alice. The caller can't change the recipient.
      </p>
      <Payment />
      <p>
        Compare <Link to={filePath('Escrow.sol')}>Escrow.sol</Link> with{' '}
        <Link to="/playground/?example=Escrow">Escrow.lean</Link>. In Solidity, the constructor
        assigns immutable fields. In Lean, <code>setup</code> returns a record that the compiler
        embeds in the deployed code. The escrow stores the amount owed in one persistent slot. Its
        reentrancy lock uses transient storage.
      </p>
      {solidity('Escrow.sol', '    address private immutable', '    function terms')}
      <p>
        The four assignments in the constructor become the four fields returned by{' '}
        <code>setup</code>. The buyer always comes from the deployment call. A caller cannot pass
        someone else's address as the buyer.
      </p>
      <Listing name="Escrow" from="def held" to="def impl" />
      <p>
        In <code>fun token seller expiry =&gt;</code>, the three names are parameters. Lean infers
        their types from <code>Constructor</code>. The constructor takes the buyer's address from{' '}
        <code>caller</code>, the equivalent of Solidity's <code>msg.sender</code>.
      </p>
    </>,
  ),
  topic(
    'Run both sides of the payment',
    <>
      <p>
        Open the{' '}
        <Link to="/playground/?example=Token" target="_blank" rel="noopener">
          Token playground
        </Link>{' '}
        in a new tab. Deploy both published builds in that tab so the contracts share a chain.
      </p>
      <ol>
        <li>
          As Alice, set <strong>Initial supply</strong> to <code>1000</code> and deploy Token. In
          the example menu, select <strong>Token escrow</strong>.
        </li>
        <li>
          Select the deployed token, choose Bob as the seller, and set{' '}
          <strong>Expiry in seconds</strong> to <code>100</code>. Click{' '}
          <strong>Deploy Escrow</strong>.
        </li>
        <li>
          Under <strong>To</strong>, choose Token. Send <code>approve</code> with Escrow as the
          spender and <code>100</code> as the allowance. Then choose Escrow and send{' '}
          <code>fund(100)</code>. Read <code>balance()</code> to confirm the deposit.
        </li>
        <li>
          Under <strong>From</strong>, choose Bob. Send <code>settle()</code>. It reverts with{' '}
          <code>NotBuyer()</code> and the balance stays at 100. Switch back to Alice and settle.
          Read Bob's <code>balanceOf</code> on Token to see the payment.
        </li>
      </ol>
      <aside>
        To test a refund, approve and fund again as Alice. Switch to Bob. Expand{' '}
        <strong>Block time</strong> and set the time to <code>100</code> before sending{' '}
        <code>settle()</code>. The transaction succeeds. Alice gets the refund and Bob's balance
        stays at 100.
      </aside>
    </>,
  ),
  topic(
    'Read the settlement rule',
    <>
      <p>
        Start with the deadline. If it has passed, the payment goes to the buyer. Otherwise only the
        buyer can settle and the payment goes to the seller. Both implementations clear the debt
        before asking the token to pay.
      </p>
      {solidity('Escrow.sol', '    function settle', '\n}')}
      <p>
        The ternary expression becomes <code>if expired then t.buyer else t.seller</code>. Both
        branches produce an address. The next line uses that address for the transfer.
      </p>
      <Listing name="Escrow" from="  settle := do" to="end Examples.Escrow" />
      <p>
        If a <code>require</code> check fails, the call reverts. The handler reads the amount,
        clears it before calling the token, and selects the recipient using the original terms. A
        failed payment reverts the write. <code>Lock.mutations</code> guards both writes against
        reentry during the token call. The installed call policy permits only{' '}
        <code>transferFrom</code> and <code>transfer</code> on the configured token.
      </p>
    </>,
  ),
  topic(
    'Prove who gets paid',
    <>
      <p>
        Assume the token transfers the amount it reports. Whenever settlement succeeds, the escrow
        pays the entire outstanding amount to the recipient fixed by the deadline, clears the debt,
        and releases the lock. An early settlement also implies that the buyer called it.
      </p>
      <Listing name="EscrowLaws" from="theorem settlement" to=" := by" />
      <p>
        The hypothesis <code>ok</code> says that the installed settlement method succeeded. The
        theorem then identifies the recipient, the amount paid, and the remaining balance. It
        assumes that the token transfers the full amount. A fee-on-transfer asset can violate that
        assumption. The <Link to="/playground/?example=EscrowLaws">full proof file</Link> also
        checks the dispatch table and proves that only the buyer can settle early.
      </p>
      <p>
        To read a shorter equality proof first, see{' '}
        <Link to="/docs/contract-laws/">From tests to proofs</Link>. Compare the cost of deploying
        and funding both implementations in <Link to="/docs/benchmarks/">size and gas</Link>.
      </p>
    </>,
  ),
];

const metrics = [
  ['init', 'Init bytes'],
  ['runtime', 'Runtime bytes'],
  ['deploy', 'Deploy gas'],
  ['first', 'First gas'],
  ['repeat', 'Repeat gas'],
] as const;
const format = new Intl.NumberFormat('en-US');

function Source({ name, compiler }: { name: string; compiler: 'omegyu' | 'solidity' }) {
  return compiler === 'omegyu' ? (
    <Link to={'/playground/?example=' + name} aria-label={name + ' in the playground'}>
      Omegyu
    </Link>
  ) : (
    <Link to={filePath(name + '.sol')} aria-label={name + '.sol'}>
      Solidity
    </Link>
  );
}

function Comparison() {
  return (
    <div className="comparison">
      <table className="bench-wide" aria-label="Contract size in bytes and receipt gas">
        <thead>
          <tr>
            <th scope="col">Contract</th>
            <th scope="col">Compiler</th>
            {metrics.map(([key, label]) => (
              <th key={key} scope="col">
                {label}
              </th>
            ))}
          </tr>
        </thead>
        {benchmark.results.map((row) => (
          <tbody key={row.name}>
            {(['omegyu', 'solidity'] as const).map((compiler, i) => (
              <tr key={compiler}>
                {i === 0 && (
                  <th rowSpan={2} scope="rowgroup">
                    {row.name}
                    <small>{row.omegyu.method}</small>
                  </th>
                )}
                <th scope="row">
                  <Source name={row.name} compiler={compiler} />
                </th>
                {metrics.map(([key]) => (
                  <td key={key}>{format.format(row[compiler][key])}</td>
                ))}
              </tr>
            ))}
          </tbody>
        ))}
      </table>
      <div className="bench-narrow">
        {benchmark.results.map((row) => (
          <table key={row.name}>
            <caption>
              {row.name}
              <small>{row.omegyu.method}</small>
            </caption>
            <thead>
              <tr>
                <th scope="col">Measure</th>
                <th scope="col">Omegyu</th>
                <th scope="col">Solidity</th>
              </tr>
            </thead>
            <tbody>
              {metrics.map(([key, label]) => (
                <tr key={key}>
                  <th scope="row">{label}</th>
                  <td>{format.format(row.omegyu[key])}</td>
                  <td>{format.format(row.solidity[key])}</td>
                </tr>
              ))}
              <tr>
                <th scope="row">Source</th>
                <td>
                  <Source name={row.name} compiler="omegyu" />
                </td>
                <td>
                  <Source name={row.name} compiler="solidity" />
                </td>
              </tr>
            </tbody>
          </table>
        ))}
      </div>
    </div>
  );
}

export const Benchmarks = [
  topic(
    'Compare the builds',
    <>
      <p>
        Start with Escrow. Both versions receive 100 tokens twice. The first call writes a new
        balance. The second updates the existing one. Compare the two gas columns for the same
        compiler first, then compare the same operation across compilers.
      </p>
      <Comparison />
      <p>
        Click a compiler name to open the source code. Init size excludes constructor arguments.
        Runtime size includes immutable values. Each call runs in a new transaction. The gas figures
        include intrinsic costs and child calls and account for capped refunds.
      </p>
      <p>
        In this run, the Omegyu contracts used less gas for both the first and repeat calls. Escrow
        and Delegation also cost less to deploy. Solidity produced smaller runtimes for Airdrop and
        Vault. These measurements depend on the inputs and storage history. For a limit over a
        family of inputs, see how to <Link to="/docs/gas-budgets/">set a gas budget</Link>.
      </p>
    </>,
  ),
  topic(
    'What each call does',
    <dl className="terms">
      <dt>Escrow</dt>
      <dd>Fund the same agreement with 100 tokens twice. Only the first deposit starts at zero.</dd>
      <dt>Delegation</dt>
      <dd>Grant a permission until time 5, then extend the same permission to time 9.</dd>
      <dt>Airdrop</dt>
      <dd>
        Claim indices 0 and 1 for one account. Both proofs have one sibling. Both flags share a
        bitmap word. The second claim empties the distributor and earns a storage refund.
      </dd>
      <dt>Vault</dt>
      <dd>
        Deposit 100 tokens twice for the same owner. The first deposit creates the share balance.
      </dd>
    </dl>,
  ),
  topic(
    'Reproduce the comparison',
    <>
      <p>
        The benchmark runs{' '}
        <a href="https://docs.soliditylang.org/en/latest/using-the-compiler.html">solc</a>{' '}
        {benchmark.solc.split('+')[0]} with the IR pipeline, {benchmark.runs} optimizer runs, the
        Prague target, and no CBOR trailer. The Solidity versions of Escrow, Airdrop, and Vault
        share <Link to={filePath('Settlement.sol')}>Settlement.sol</Link>. Vault uses{' '}
        <Link to={filePath('Math.sol')}>OpenZeppelin Math</Link> 5.6.1 for full-precision
        arithmetic. For each test that transfers tokens, both implementations use the same Omegyu
        ERC-20 token.
      </p>
      <Terminal
        name="Terminal at the repository root"
        text={'nix develop\njust docs-install\njust artifacts\njust compare'}
      />
      <p>
        The driver checks the ABI and runs each pair on fresh instances of{' '}
        <a href="https://github.com/wighawag/revm-wasm">revm-wasm</a> using revm {benchmark.version}
        . It compares addresses, status, return or revert data, and logs. The Lean EVM also replays
        the {benchmark.results.reduce((n, r) => n + r.steps, 0)} Omegyu transactions and checks gas,
        destination, status, and output. These tests cover the listed scenarios. They don't prove
        that both implementations agree for every input.
      </p>
      <p>
        <Link to={filePath('benchmark.json')}>Inspect the measurements as JSON</Link>
      </p>
    </>,
  ),
];
