import { useId, useState } from 'react';
import trace from './generated/trace.json';
import history from './generated/history.json';
import './lessons.css';

const format = new Intl.NumberFormat('en-US').format;
function Pick({
  label,
  choices,
  selected,
  select,
}: {
  label: string;
  choices: string[];
  selected: number;
  select: (i: number) => void;
}) {
  return (
    <fieldset aria-label={label} className="picks">
      {choices.map((item, i) => (
        <button key={item} aria-pressed={selected === i} onClick={() => select(i)}>
          {item}
        </button>
      ))}
    </fieldset>
  );
}

// Keep the route readable without motion. Only the pulse is decorative.
function Flow({ steps }: { steps: [string, string][] }) {
  return (
    <ol className="lesson-flow">
      {steps.map(([label, value]) => (
        <li key={label}>
          {label}
          <strong>{value}</strong>
        </li>
      ))}
    </ol>
  );
}

export function Dispatch() {
  const [write, change] = useState(0);
  const input = write ? trace.first.input : trace.read.input;
  return (
    <figure className="instrument lesson">
      <figcaption>
        Which code runs?<span>Starting value 7</span>
      </figcaption>
      <Pick label="Method" choices={['count()', 'increment()']} selected={write} select={change} />
      <Flow
        key={input}
        steps={[
          ['Selector', '0x' + input],
          ['Handler', write ? '7 + 1' : 'load 7'],
          ['Stored after', write ? '8' : '7'],
        ]}
      />
      <div className="storage-bytes">
        <span>Storage after the call</span>
        <span>32 bytes</span>
        <div key={write} aria-hidden="true">
          {Array.from({ length: 31 }, (_, i) => (
            <span key={i}>00</span>
          ))}
          <b>{write ? '08' : '07'}</b>
        </div>
      </div>
      <output className="result">
        {write ? 'Writes 8 to storage' : 'Leaves storage unchanged'}
        <strong>{write ? 'No return value' : 'Returns 7'}</strong>
      </output>
      <small>Both contracts use the same four selector bytes. Each choice starts from 7.</small>
    </figure>
  );
}

export function TransferPolicy() {
  const [scenario, choose] = useState(0);
  const checks = [
    ['Destination', scenario === 1 ? 'Another token' : 'Fixed token', scenario !== 1],
    ['Method', scenario === 2 ? 'approve' : 'transfer', scenario !== 2],
    ['Payment', '0 wei', true],
  ] as const;
  const allowed = checks.every(([, , pass]) => pass);
  return (
    <figure className="instrument lesson policy">
      <figcaption>
        Which calls does the airdrop allow?<span>One allocation of 100 tokens</span>
      </figcaption>
      <Pick
        label="Proposed change"
        choices={['Original', 'Other token', 'Approve', 'Pay 101']}
        selected={scenario}
        select={choose}
      />
      <ol className="policy-gates" key={scenario}>
        {checks.map(([label, value, pass]) => (
          <li key={label} data-pass={pass}>
            <span>{label}</span>
            <b>{value}</b>
            <strong>{pass ? 'Matches' : 'Mismatch'}</strong>
          </li>
        ))}
      </ol>
      <output className="result" data-warning={!allowed}>
        <span>
          {checks[1][1]}(Alice, {scenario === 3 ? 101 : 100})
        </span>
        <strong>{allowed ? 'Policy allows the call' : 'Policy rejects the call'}</strong>
      </output>
      <small>
        {
          [
            'The token address, signature, and ether value match. The settlement law checks the recipient and amount.',
            'The signature matches, but only the token set at deployment can receive a call.',
            'The correct token cannot receive an approval. Only transfer is in the policy.',
            'The policy lets the handler choose the amount. Paying 101 for a claim of 100 would break the settlement law.',
          ][scenario]
        }
      </small>
    </figure>
  );
}

export function Expiry() {
  const [other, change] = useState(0);
  const [time, tick] = useState(9);
  const id = useId();
  const end = other ? 0 : 10;
  const allowed = time < end;
  return (
    <figure className="instrument lesson">
      <figcaption>
        Can Bob act for Alice?<span>One grant expires at 10</span>
      </figcaption>
      <Pick label="Requested scope" choices={['Spend', 'Vote']} selected={other} select={change} />
      <Flow
        key={other}
        steps={[
          ['Principal', 'Alice'],
          ['Operator', 'Bob'],
          ['Scope', other ? 'Vote' : 'Spend'],
        ]}
      />
      <label htmlFor={id}>
        Block timestamp <strong>{time}</strong>
      </label>
      <div className="expiry-scale">
        <div className="expiry-window" style={{ width: (end / 15) * 100 + '%' }} />
        <input
          id={id}
          type="range"
          min={0}
          max={15}
          value={time}
          onChange={(e) => tick(e.target.valueAsNumber)}
        />
      </div>
      <div className="expiry-ticks" aria-hidden="true">
        <span>0</span>
        <span>5</span>
        <span>10</span>
        <span>15</span>
      </div>
      <output className="result" data-warning={!allowed}>
        <span>
          {time} &lt; {end} is {String(allowed)}
        </span>
        <strong>{other ? 'No grant for this scope' : allowed ? 'Allowed' : 'Expired'}</strong>
      </output>
      <small>
        Only the Spend key has a stored expiry. Both names stand for distinct 32-byte scope
        identifiers.
      </small>
    </figure>
  );
}

export function Seat() {
  const [committee, choose] = useState(0);
  return (
    <figure className="instrument lesson">
      <figcaption>
        What fits in one seat?<span>Member</span>
      </figcaption>
      <Pick
        label="Seat type"
        choices={['Signer', 'Committee']}
        selected={committee}
        select={choose}
      />
      <div className="seat-shape" key={committee}>
        <div className="seat-parent">{committee ? 'committee' : 'signer'}</div>
        <svg viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true">
          <path
            d="M0 50 H22 Q38 50 44 41 L55 33 Q61 24 77 24 H100 M22 50 Q38 50 44 59 L55 67 Q61 76 77 76 H100"
            pathLength="1"
            vectorEffect="non-scaling-stroke"
          />
        </svg>
        <div className="seat-fields">
          <span>
            {committee ? 'Council' : 'Address'}
            <b>{committee ? '2 of 3 reviewers' : 'Alice'}</b>
          </span>
          <span>
            U8<b>Weight 1</b>
          </span>
        </div>
      </div>
      <output className="result">
        {committee ? 'The council decides the vote.' : 'Alice decides the vote.'}
        <strong>{committee ? 'No account field' : 'No council field'}</strong>
      </output>
    </figure>
  );
}

export function Reentry() {
  const [nested, choose] = useState(0);
  return (
    <figure className="instrument lesson">
      <figcaption>
        While the token runs<span>Outer call to fund</span>
      </figcaption>
      <Pick
        label="Token behavior"
        choices={['Return true', 'Call settle()']}
        selected={nested}
        select={choose}
      />
      <div className="call-lanes">
        <div className="call-lane">
          <b>Escrow</b>
          <b>Token</b>
        </div>
        <div className="call-lane">
          <span>Lock set</span>
          <i>transferFrom</i>
        </div>
        <div className="call-lane returning" key={nested}>
          <span>{nested ? 'Lock busy' : 'Unlock'}</span>
          <i>{nested ? 'settle()' : 'true'}</i>
        </div>
        {!!nested && (
          <div className="call-lane refused">
            <span>Revert</span>
            <i>Reentered()</i>
          </div>
        )}
      </div>
      <output className="result" data-warning={!!nested}>
        {nested ? 'The lock is still set.' : 'The token reports success.'}
        <strong>{nested ? 'Nested call rejected' : 'Funding completes'}</strong>
      </output>
      <small>
        {nested
          ? 'The token can catch the failure. If it propagates the revert, the outer payment also rolls back.'
          : 'This example assumes a standard token and valid funding terms.'}
      </small>
    </figure>
  );
}

export function Witness() {
  const [broken, change] = useState(0);
  const [state, set] = useState(2);
  const returned = broken ? Math.min(state, 1) : state;
  return (
    <figure className="instrument lesson">
      <figcaption>
        Two passing assertions<span>Try a third state</span>
      </figcaption>
      <Pick
        label="Getter"
        choices={['Stored value', 'Cap at 1']}
        selected={broken}
        select={change}
      />
      <div className="witnesses">
        {Array.from({ length: 6 }, (_, n) => (
          <button
            key={n}
            aria-label={'Stored value ' + n}
            aria-pressed={state === n}
            onClick={() => set(n)}
            data-mismatch={!!broken && n > 1}
          >
            <b>{n}</b>
            <span>{n < 2 ? 'test' : broken ? 'fail' : 'match'}</span>
          </button>
        ))}
      </div>
      <output className="result" data-warning={state !== returned}>
        <span>
          Stored {state}, returned {returned}
        </span>
        <strong>{state === returned ? 'Matches this state' : 'Counterexample'}</strong>
      </output>
      <small>
        The two tests check 0 and 1. This diagram compares six examples. Lean checks the general
        statement below.
      </small>
    </figure>
  );
}

export function GasLimit() {
  const bound = trace.first.bound.gas;
  const firstCost = trace.first.gross;
  const gap = bound - firstCost;
  const [index, select] = useState(1);
  const budgets = [bound - 1, bound, bound + 1000];
  const budget = budgets[index]!;
  return (
    <figure className="instrument lesson">
      <figcaption>
        Does the bound fit?<span>Execution gas only</span>
      </figcaption>
      <Pick
        label="Declared gas limit"
        selected={index}
        select={select}
        choices={budgets.map(format)}
      />
      <div className="budget-meter">
        {(
          [
            ['First call', trace.first.gross],
            ['Repeat', trace.again.gross],
            ['Bound', bound],
            ['Budget', budget],
          ] as const
        ).map(([label, n]) => (
          <div key={label}>
            {label}
            <div>
              <b style={{ width: (100 * n) / (bound + 1000) + '%' }} />
            </div>
            <strong>{format(n)}</strong>
          </div>
        ))}
      </div>
      {gap > 0 && gap <= 10 && (
        <div className="gas-detail">
          <div>
            <span>Gap above the first call</span>
            <b>{format(bound)}</b>
          </div>
          <div className="gas-units" aria-hidden="true">
            {Array.from({ length: gap }, (_, i) => (
              <i key={i} data-covered={firstCost + i < budget}>
                +{i + 1}
              </i>
            ))}
          </div>
        </div>
      )}
      <output className="result" data-warning={budget < bound}>
        <span>
          {format(bound)} {budget <= bound ? (budget === bound ? '=' : '>') : '<'} {format(budget)}
        </span>
        <strong>
          {budget < bound
            ? 'Short by 1 gas'
            : budget === bound
              ? 'Fits exactly'
              : '1,000 gas to spare'}
        </strong>
      </output>
      <small>
        These numbers come from the published counter. Change the declaration below to check a
        budget in Lean.
      </small>
    </figure>
  );
}

const ages = history.measurements.map((r) => r.depth);

export function HistoryWindows() {
  const [index, select] = useState(2);
  const { depth, recent, archived } = history.measurements[index]!;
  const block = format(history.block - depth);
  const opcode = recent.hash === depth;
  const served = archived.hash === depth;
  return (
    <figure className="instrument lesson history-windows">
      <figcaption>
        How far back can I read?<span>Current block {format(history.block)}</span>
      </figcaption>
      <div className="history-prompt">Blocks back</div>
      <Pick label="Blocks back" choices={ages.map(format)} selected={index} select={select} />
      <div className="history-bands" aria-hidden="true">
        <div>
          <b>Depth</b>
          {ages.map((age) => (
            <span key={age}>{format(age)}</span>
          ))}
        </div>
        <div>
          <b>BLOCKHASH</b>
          {history.measurements.map((r) => (
            <i key={r.depth} data-served={r.recent.hash === r.depth} />
          ))}
        </div>
        <div>
          <b>EIP-2935</b>
          {history.measurements.map((r) => (
            <i key={r.depth} data-served={r.archived.hash === r.depth} />
          ))}
        </div>
        <div className="depth-marker" style={{ left: ((index + 0.5) * 100) / ages.length + '%' }} />
      </div>
      <output className="result" data-warning={!served}>
        <b>Block {block}</b>
        <span>BLOCKHASH {opcode ? 'returns the hash' : 'returns zero'}</span>
        <span>EIP-2935 {served ? 'returns the hash' : 'reverts'}</span>
      </output>
      <table>
        <caption>Receipt gas at this depth</caption>
        <thead>
          <tr>
            <th>Method</th>
            <th>First</th>
            <th>Repeat</th>
          </tr>
        </thead>
        <tbody>
          <tr>
            <th scope="row">recent</th>
            <td>{format(recent.first)}</td>
            <td>{format(recent.repeat)}</td>
          </tr>
          <tr>
            <th scope="row">archived</th>
            <td>{format(archived.first)}</td>
            <td>{format(archived.repeat)}</td>
          </tr>
        </tbody>
      </table>
      <small>
        Each column in the diagram shows one tested depth. Deployment used{' '}
        {format(history.creation)} gas. Each read ran in a separate transaction on the Lean EVM.
      </small>
    </figure>
  );
}

/** Each prefix ends in a settled receipt. A revert still adds to the bill. */
export function CounterHistory() {
  const [active, select] = useState(1);
  const rows = trace.checkpoints;
  const current = rows[active]!;
  const prior = rows[active - 1]?.stored ?? 0;
  const prefix = rows.slice(0, active + 1);
  const billed = prefix.reduce((sum, row) => sum + row.used, 0);
  const limit = prefix.reduce((sum, row) => sum + row.bound, 0);
  const total = rows.reduce((sum, row) => sum + row.bound, 0);
  return (
    <figure className="instrument lesson checkpoints">
      <figcaption>
        Counter after each call<span>Starting value 0</span>
      </figcaption>
      <fieldset className="receipts" aria-label="Select a transaction">
        {rows.map((row, i) => (
          <button
            key={i}
            type="button"
            aria-pressed={active === i}
            data-failed={!row.success}
            data-past={i <= active}
            onClick={() => select(i)}
          >
            <b>{i + 1}</b>
            {row.input === trace.read.input
              ? 'count()'
              : row.input === trace.first.input
                ? 'increment()'
                : '0x' + row.input}
            <strong>{row.success ? 'Value ' + row.stored : 'Revert'}</strong>
          </button>
        ))}
      </fieldset>
      <output>
        <span className="result" data-warning={!current.success}>
          <strong>
            {!current.success ? 'Reverted' : prior === current.stored ? 'Read' : 'Updated'} {prior}{' '}
            &rarr; {current.stored}
          </strong>
          <span>+{format(current.used)} gas</span>
        </span>
        <span className="gas-tally">
          {(
            [
              ['Gas billed', billed],
              ['Upper bound', limit],
            ] as const
          ).map(([label, gas]) => (
            <span key={label}>
              {label}
              <span className="gas-track" aria-hidden="true">
                <i style={{ width: (100 * gas) / total + '%' }} />
              </span>
              <b>{format(gas)}</b>
            </span>
          ))}
        </span>
      </output>
      <small>
        Select a call to see the gas billed so far and its upper bound. Both totals exclude
        deployment.
      </small>
    </figure>
  );
}
