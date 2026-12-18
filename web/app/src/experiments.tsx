import { useState, useId } from 'react';
import { Link } from 'react-router';

// These controls illustrate the guide's examples. They never affect an editor
// draft or a deployed instance in the playground.
export function Slot() {
  const [offset, set] = useState(128);
  const id = useId();
  const end = offset + 127;
  const overlap = Math.max(0, 64 - offset);
  return (
    <figure className="instrument slot-demo">
      <figcaption>
        <label htmlFor={id}>
          Bit offset of <code>total</code>
        </label>
        <span>AtBit {offset} U128</span>
      </figcaption>
      <div className="slot-grid" aria-hidden="true">
        <div className="scale">
          <span>255</span>
          <span>192</span>
          <span>128</span>
          <span>64</span>
          <span>0</span>
        </div>
        <div className="bit-field amount" style={{ right: offset / 2.56 + '%' }}>
          total
        </div>
        <div className="bit-field counter">count</div>
        {overlap > 0 && (
          <div
            className="collision"
            style={{ right: offset / 2.56 + '%', width: overlap / 2.56 + '%' }}
          />
        )}
      </div>
      <input
        type="range"
        id={id}
        dir="rtl"
        min={0}
        max={128}
        value={offset}
        onChange={(e) => set(e.currentTarget.valueAsNumber)}
      />
      <div className="picks">
        {[128, 96, 64, 32, 0].map((n) => (
          <button key={n} type="button" aria-pressed={offset === n} onClick={() => set(n)}>
            {n}
          </button>
        ))}
      </div>
      <output htmlFor={id} className="result" data-warning={!!overlap}>
        <span>
          <code>total</code> uses bits {offset} to {end}. <code>count</code> uses bits 0 to 63.
        </span>
        <strong>
          {overlap ? (overlap === 1 ? '1 bit overlaps' : overlap + ' bits overlap') : 'No overlap'}
        </strong>
      </output>
      <small>
        This diagram shows one 256-bit slot. To check the layout in Lean, change the offset in the
        example and click <strong>Check</strong>.
      </small>
    </figure>
  );
}

export function Payment() {
  const [time, change] = useState(99);
  const [sender, select] = useState('Alice');
  const refund = time >= 100;
  const refused = !refund && sender !== 'Alice';
  const recipient = refund ? 'Alice' : 'Bob';
  return (
    <figure className="instrument settlement">
      <figcaption>
        Who receives the tokens?<span>100 tokens in escrow</span>
      </figcaption>
      <div className="decision">
        <fieldset>
          <legend>Caller</legend>
          <div className="picks">
            {['Alice', 'Bob'].map((who) => (
              <button
                type="button"
                key={who}
                aria-pressed={sender === who}
                onClick={() => select(who)}
              >
                {who}
              </button>
            ))}
          </div>
        </fieldset>
        <fieldset>
          <legend>Block timestamp</legend>
          <div className="picks">
            {[99, 100, 101].map((t) => (
              <button type="button" key={t} aria-pressed={time === t} onClick={() => change(t)}>
                {t}
              </button>
            ))}
          </div>
        </fieldset>
      </div>
      <div className="settlement-path" aria-hidden="true">
        {['Alice', 'Escrow', 'Bob'].map((account, i) => {
          const holds = refused ? i === 1 : account === recipient;
          return (
            <div key={account} data-holds={holds}>
              <span>{account}</span>
              <b>{holds ? 100 : 0}</b>
              {i === 1 && !refused && (
                <span key={recipient} className={'token-wire ' + (refund ? 'refund' : 'pay')} />
              )}
            </div>
          );
        })}
      </div>
      <output className="result" data-warning={refused}>
        <span>
          {time < 100
            ? 'Before the deadline'
            : time === 100
              ? 'At the deadline'
              : 'After the deadline'}
        </span>
        <strong>
          {refused
            ? 'Call reverts with NotBuyer()'
            : refund
              ? 'Alice gets a refund'
              : 'Bob gets paid'}
        </strong>
      </output>
      <small>
        This example assumes the token transfers the exact amount. To run the transactions, open the{' '}
        <Link to="/playground/?example=Token">Token playground</Link>.
      </small>
    </figure>
  );
}
