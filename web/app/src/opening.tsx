import { useState } from 'react';
import data from './generated/paths.json';
import './opening.css';

function Digest({ hex }: { hex: string }) {
  return <b title={'0x' + hex}>{hex.slice(0, 6)}&hellip;</b>;
}

export function OpeningPath() {
  const [index, select] = useState(2);
  const [changed, change] = useState(false);
  const proof = data.paths[index]!;
  const result = proof.cases[Number(changed)]!;
  const pair = index >> 1;
  return (
    <figure className="instrument lesson opening">
      <figcaption>
        Which hashes do you need?<span>Perfect tree of height 2</span>
      </figcaption>
      <div className="tree">
        <svg viewBox="0 0 400 240" preserveAspectRatio="none" aria-hidden="true">
          {[0, 1, 2, 3].map((i) => (
            <path
              key={i}
              data-path={i === index}
              data-proof={i === (index ^ 1)}
              d={'M' + (50 + 100 * i) + ' 212 V171 H' + (i < 2 ? 100 : 300) + ' V120'}
            />
          ))}
          {[0, 1].map((i) => (
            <path
              key={i}
              data-path={i === pair}
              data-proof={i !== pair}
              d={'M' + (100 + 200 * i) + ' 120 V73 H200 V34'}
            />
          ))}
        </svg>
        <div className="root" data-bad={!result.accepted} key={result.root}>
          Computed root <Digest hex={result.root} />
        </div>
        {[0, 1].map((side) => (
          <div
            key={side === pair ? result.parent : proof.other}
            className="branch"
            data-proof={side !== pair}
          >
            {side === pair ? 'Computed' : 'Sibling 2'}
            <Digest hex={side === pair ? result.parent : proof.other} />
          </div>
        ))}
        {data.leaves.map((value, i) => (
          <button
            key={i}
            aria-pressed={index === i}
            aria-label={'Select leaf ' + i}
            onClick={() => select(i)}
            data-proof={i === (index ^ 1)}
          >
            {i === (index ^ 1) ? 'Sibling 1' : 'Leaf ' + i}
            <b>{index === i ? result.value : value}</b>
          </button>
        ))}
      </div>
      <label className="alter">
        <input
          type="checkbox"
          checked={changed}
          onChange={(e) => change(e.currentTarget.checked)}
        />{' '}
        Add 1 to the selected leaf
      </label>
      <output className="result" data-warning={!result.accepted}>
        <span>
          Stored root <Digest hex={data.root} />
        </span>
        <strong>{result.accepted ? 'Roots match' : 'Different root'}</strong>
      </output>
      <small>
        Index {index} in binary is {index.toString(2).padStart(2, '0')}. Read the bits from right to
        left. Place {proof.sibling} on the {index % 2 ? 'left' : 'right'}, then place the other
        pair's hash on the {pair ? 'left' : 'right'}. Lean computed all eight examples. The diagram
        shortens the hashes.
      </small>
    </figure>
  );
}
