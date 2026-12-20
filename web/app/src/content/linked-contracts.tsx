import { useId, useState } from 'react';
import { Link } from 'react-router';
import { sourcePath } from '../catalog';
import study from '../generated/vault.json';
import { Listing, topic } from './topic';

const format = (n: number) => n.toLocaleString('en-US');
const deposit = study.methods.find((row) => row.method === 'deposit')!;

function MethodPrices() {
  const [selected, setSelected] = useState(deposit);
  const id = useId();
  return (
    <figure className="instrument vault-prices">
      <figcaption>
        <label htmlFor={id}>Vault method</label>
        <select
          id={id}
          value={selected.method}
          onChange={(e) => setSelected(study.methods[e.currentTarget.selectedIndex]!)}
        >
          {study.methods.map((row) => (
            <option key={row.method}>{row.method}</option>
          ))}
        </select>
      </figcaption>
      <div aria-live="polite" aria-atomic="true">
        <div className="vault-total">
          <strong>{format(selected.gas)}</strong> execution gas at most
        </div>
        <div className="vault-track" aria-hidden="true">
          <span style={{ width: (100 * selected.local) / selected.gas + '%' }} />
        </div>
        <dl className="vault-split">
          <div>
            <dt>Vault</dt>
            <dd>{format(selected.local)}</dd>
          </div>
          <div>
            <dt>{selected.child ? 'Token.' + selected.child : 'No external call'}</dt>
            <dd>{format(selected.children)}</dd>
          </div>
        </dl>
        <small>
          Peak stack of {selected.stack} words and peak memory of {selected.memory}{' '}
          {selected.memory === 1 ? 'word' : 'words'} across the call tree.
        </small>
      </div>
    </figure>
  );
}

function NestedPrice() {
  const [gas, change] = useState(50_000);
  const id = useId();
  return (
    <figure className="instrument quote">
      <figcaption>
        <label htmlFor={id}>Assumed token gas bound</label>
        <strong>{format(gas)}</strong>
      </figcaption>
      <input
        type="range"
        min="10000"
        max="100000"
        step="1000"
        value={gas}
        id={id}
        aria-valuetext={format(gas) + ' gas'}
        onChange={(e) => change(e.currentTarget.valueAsNumber)}
      />
      <div className="vault-total" aria-live="polite">
        <strong>{format(deposit.local + gas)}</strong> execution gas at most
      </div>
      <small>
        Vault {format(deposit.local)} + token {format(gas)}. This assumes the token returns or
        reverts with at most {study.replyWords} words of data.
      </small>
    </figure>
  );
}

export const LinkedContracts = [
  topic(
    'Set a gas limit',
    <>
      <p>
        When someone deposits assets, the vault calls <code>transferFrom</code> on the token. If the
        asset runs Omegyu's <Link to={sourcePath('Omegyu.Std.ERC.Token')}>Token</Link>, use{' '}
        <code>Vault.certifyWithToken</code> to include both contracts in the deposit limit.
      </p>
      <Listing name="Vault" from="def budgets" to="end Omegyu.Std.Vault" />
      <p>
        Replace <code>0x1234</code> with the address you pass to the vault constructor.{' '}
        <code>certify_links</code> checks the limits when Lean checks the file. Try changing the
        deposit limit to <code>146_051</code>. Lean reports the shortfall and shows how much gas
        each contract needs.
      </p>
      <MethodPrices />
      <p>
        Choose any of the {study.methods.length} vault methods. Omegyu infers bounds for methods you
        leave out. It adds the gas bounds and takes the larger stack and memory peaks. Each word
        holds 32 bytes.
      </p>
      <p>
        The vault bound reserves up to 2,600 gas for a cold delegation lookup under EIP-7702. Use{' '}
        <code>.total</code> to limit execution gas across the call tree. To limit only the vault's
        work, use <code>.plusCalls 77_298</code> for the deposit. The transaction also pays
        intrinsic gas. The final charge accounts for refunds and the calldata floor.
      </p>
    </>,
  ),
  topic(
    'Link an address to an implementation',
    <>
      <p>
        You can calculate the asset address later and call <code>budgets asset</code>. The result is
        an <code>Except</code> with either the checked table or an error. The{' '}
        <Link to={sourcePath('Omegyu.Std.ERC.Vault.Law.Resources')}>vault policy</Link> uses the
        token's <code>transferFrom</code> certificate for deposits, mints, and donations.
        Withdrawals and redemptions use <code>transfer</code>.
      </p>
      <p>
        To reuse a proof about the callee, bind its address and certified endpoint in a{' '}
        <Link to={sourcePath('Omegyu.Compile.Resources.Provider', 59)}>Provider</Link>. State the
        behavior it guarantees and any assumptions it makes about its own calls. Use{' '}
        <code>provider.method</code> to get a price for a signature. Pass each method's{' '}
        <code>dependency</code> and your limits to{' '}
        <Link to={sourcePath('Omegyu.Compile.Resources.LinkedLimits')}>Endpoint.certifyLinks</Link>.
      </p>
      <p>
        The bound applies if each call reaches the specified address, runs the certified code with
        its immutable values, invokes the expected method in the right mode, and receives enough
        gas. An ERC-20 interface alone gives no gas guarantee. The declaration adds no on-chain code
        check.
      </p>
      <p>
        A client that calls Vault can reuse the{' '}
        <Link to={sourcePath('Omegyu.Std.ERC.Vault.Law.Protocol', 73)}>linked price</Link> and the{' '}
        <Link to={sourcePath('Omegyu.Std.ERC.Vault.Law.Protocol', 80)}>backing guarantee</Link>.
        Register both Vault and Token in the client's network. Lean then derives the payment
        guarantee from Token's installed handlers. See how to{' '}
        <Link to="/docs/lifetime/#prove-that-recorded-assets-are-backed">
          follow the reserve across transactions
        </Link>
        .
      </p>
    </>,
  ),
  topic(
    'Keep an unknown cost in the formula',
    <>
      <p>
        If you have no certificate for the token, use <code>Dependency.external</code> to supply a
        gas bound <code>x</code> and a limit on return and revert data. Keep the same reply limit as
        Token and the deposit bound becomes <code>{format(deposit.local)} + x</code>. A larger reply
        can increase the cost of copying data and expanding memory.
      </p>
      <NestedPrice />
      <p>
        A client can take a vault address as an argument and call <code>deposit</code> once. If the
        client's local execution costs at most 5,429 gas, the combined execution bound with the same
        reply limit is{' '}
        <code>
          5,429 + {format(deposit.local)} + x = {format(5_429 + deposit.local)} + x
        </code>
        . This includes the token call once.
      </p>
      <p>
        If the vault caps the gas it forwards, you can use that cap for <code>x</code>.
      </p>
      <p>
        Lean rejects a link that promises to fund a certified method when the caller requests less
        than its bound. A particular call might still fit. At execution the EVM can reduce the grant
        under its 63/64 rule, so the proof also requires that the callee actually receives enough
        gas.
      </p>
    </>,
  ),
];
