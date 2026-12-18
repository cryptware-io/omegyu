import { useId, useState } from 'react';
import { Link } from 'react-router';
import { filePath } from './catalog';
import { displayFile } from './file-syntax';
import { Arrow } from './arrow';
import trace from './generated/trace.json';
import { artifact } from './generated/sources.json';

const displays = {
  creation: 'Creation',
  first: 'First increment',
  again: 'Next increment',
  read: 'Getter',
} as const;
type Transaction = keyof typeof displays;
const keys = Object.keys(displays) as Transaction[];
const num = (value: number) => value.toLocaleString('en-US');

export function Receipts() {
  return (
    <figure className="receipt">
      <figcaption>
        Counter on Prague <span>Observed / certified maximum</span>
      </figcaption>
      {/* oxlint-disable-next-line jsx-a11y/no-noninteractive-tabindex -- Keyboard users can scroll the comparison on narrow screens. */}
      <section tabIndex={0} aria-label="Counter resource comparison">
        <table>
          <thead>
            <tr>
              <th scope="col">Transaction</th>
              <th scope="col">Gas used</th>
              <th scope="col">Execution</th>
              <th scope="col">Memory</th>
              <th scope="col">Stack</th>
            </tr>
          </thead>
          <tbody>
            {keys.map((key) => {
              const r = trace[key];
              return (
                <tr key={key}>
                  <th scope="row">{displays[key]}</th>
                  <td data-label="Gas used">{num(r.used)}</td>
                  <td data-label="Execution">
                    {num(r.gross)} / {num(r.bound.gas)}
                  </td>
                  <td data-label="Memory">
                    {r.memory} / {r.bound.memory}
                  </td>
                  <td data-label="Stack">
                    {r.stack} / {r.bound.stack}
                  </td>
                </tr>
              );
            })}
          </tbody>
        </table>
      </section>
      <small>
        Gas used includes intrinsic gas. Execution excludes it. Memory and stack use words.
      </small>
    </figure>
  );
}

export function Quote() {
  const [size, change] = useState(33);
  const id = useId();
  const b = trace.quotes[size]!;
  const max = trace.quotes.length - 1;
  return (
    <figure className="instrument quote">
      <figcaption>
        <label htmlFor={id}>Message length</label>
        <strong>{num(size)} bytes</strong>
      </figcaption>
      <input
        id={id}
        type="range"
        min={0}
        max={max}
        value={size}
        aria-valuetext={size + ' bytes'}
        onChange={(e) => change(e.currentTarget.valueAsNumber)}
      />
      <div className="picks">
        {[0, 31, 32, 33, 64, 512, max].map((n) => (
          <button type="button" key={n} onClick={() => change(n)} aria-pressed={size === n}>
            {num(n)}
          </button>
        ))}
      </div>
      <dl aria-live="polite" className="meters">
        {[
          ['Execution gas', num(b.gas)],
          ['Memory words', b.memory],
          ['Stack words', b.stack],
        ].map(([label, value]) => (
          <div key={label}>
            <dt>{label}</dt>
            <dd>{value}</dd>
          </div>
        ))}
      </dl>
      <small>
        Certified limits for hash256(bytes) with {Math.ceil(size / 32)} input{' '}
        {size > 0 && size <= 32 ? 'word' : 'words'}. Gas excludes the intrinsic cost.
      </small>
    </figure>
  );
}

export function Council() {
  const [votes, set] = useState([true, true, false, true]);
  const count = votes.slice(1).filter(Boolean).length;
  const pass = count >= 2;
  const accepted = votes[0] && pass;
  const toggle = (i: number) => set(votes.map((v, j) => (j === i ? !v : v)));
  const ballot = (i: number, title: string) => (
    <label key={i}>
      <input type="checkbox" checked={votes[i]!} onChange={() => toggle(i)} />
      {title}
    </label>
  );
  return (
    <figure className="instrument ballots">
      <figcaption>
        Treasury vote <span>One digest, four signers</span>
      </figcaption>
      <div className="vote-row">
        <fieldset>
          <legend>Lead (weight 2)</legend>
          {ballot(0, 'Lead signer')}
        </fieldset>
        <fieldset>
          <legend>Committee (weight 1)</legend>
          {['A', 'B', 'C'].map((v, i) => ballot(i + 1, 'Reviewer ' + v))}
        </fieldset>
      </div>
      <div aria-live="polite" className="result" data-warning={!accepted}>
        <span>
          {count} of 3 reviewers / weight {(votes[0] ? 2 : 0) + (pass ? 1 : 0)} of 3
        </span>
        <strong>{accepted ? 'Approved (0x1626ba7e)' : 'Refused (0xffffffff)'}</strong>
      </div>
    </figure>
  );
}

const traceLines = displayFile('Trace.json', JSON.stringify(trace)).steps;

export function ExecutionTrace() {
  const [which, change] = useState<Transaction>('first');
  const id = useId();
  const [position, select] = useState(trace.first.steps.findIndex((step) => step.op === 'SLOAD'));
  const receipt = trace[which];
  const step = receipt.steps[position]!;
  const code = (which === 'creation' ? artifact.bytecode : artifact.deployedBytecode).slice(2);
  const byte = 2 * step.pc;
  const spent = receipt.steps.slice(0, position + 1).reduce((sum, item) => sum + item.gas, 0);
  const last = receipt.steps.length - 1;
  function choose(key: Transaction) {
    const steps = trace[key].steps;
    const same = steps.findIndex((s) => s.pc === step.pc && s.op === step.op);
    select(Math.max(0, same));
    change(key);
  }
  return (
    <figure className="instrument execution-trace">
      <figcaption>
        Counter <span>Recorded Pectra execution</span>
      </figcaption>
      <div className="picks">
        {keys.map((k) => (
          <button type="button" key={k} aria-pressed={k === which} onClick={() => choose(k)}>
            {displays[k]}
          </button>
        ))}
      </div>
      <div className="instruction">
        <span>PC {step.pc}</span>
        <strong>{step.op}</strong>
        <span>+{num(step.gas)} gas</span>
      </div>
      <div className="instruction-rail" aria-hidden="true">
        {receipt.steps.map((s, i) => (
          <i
            key={i}
            className={i === position ? 'now' : i < position ? 'done' : ''}
            style={{ height: (s.stack + 1) * 6 }}
          />
        ))}
      </div>
      <div className="scrubber">
        <button
          type="button"
          aria-label="Previous instruction"
          disabled={!position}
          onClick={() => select(position - 1)}
        >
          <Arrow direction="left" />
        </button>
        <label className="sr" htmlFor={id}>
          Executed instruction
        </label>
        <input
          id={id}
          type="range"
          min={0}
          max={last}
          value={position}
          aria-valuetext={`Step ${position + 1} of ${last + 1}, ${step.op}, ${step.gas} gas`}
          onChange={(e) => select(e.currentTarget.valueAsNumber)}
        />
        <button
          type="button"
          aria-label="Next instruction"
          disabled={position === last}
          onClick={() => select(position + 1)}
        >
          <Arrow />
        </button>
      </div>
      <section className="byte-window" aria-label="Instruction in the executed image">
        <code>
          {code.slice(0, byte)}
          <mark>{step.bytes}</mark>
          {code.slice(byte + step.bytes.length)}
        </code>
      </section>
      <dl aria-live="polite" className="meters">
        <div>
          <dt>
            Step {position + 1}/{last + 1} / {step.op}
          </dt>
          <dd>{num(spent)} gas</dd>
        </div>
        <div>
          <dt>Stack before</dt>
          <dd>{step.stack} words</dd>
        </div>
        <div>
          <dt>Memory after</dt>
          <dd>{step.memory} words</dd>
        </div>
      </dl>
      <small>
        Total gas {num(receipt.used)} / intrinsic {num(receipt.intrinsic)} / execution{' '}
        {num(receipt.gross)}
        {which === 'creation' ? ' including code deposit' : ''}.{' '}
        <Link to={filePath('Trace.json', traceLines[which]![position])}>
          Inspect step {position + 1} in Trace.json
        </Link>
        .
      </small>
    </figure>
  );
}
