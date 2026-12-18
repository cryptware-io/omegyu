import { Link } from 'react-router';
import { filePath } from '../catalog';
import { Dispatch, Expiry, Seat } from '../lessons';
import { solidity } from './parallel';
import { Listing, topic } from './topic';

export const CounterWalkthrough = [
  topic(
    'Start with the interface',
    <>
      <p>
        A wallet can call <code>count()</code> to read a number or send <code>increment()</code> to
        add one. Keep the same function names and input types. You can use the same ABI client with
        either implementation.
      </p>
      {solidity('Guide.sol', 'interface ICounter', 'contract Counter')}
      <p>
        In Lean, read each field as a function signature. The name goes on the left of the colon.
        The type goes on the right. <code>View U256</code> reads an unsigned integer. A{' '}
        <code>Call</code> can change state. Its result here is <code>Unit</code>, so the caller
        receives no return data.
      </p>
      <Listing name="Counter" from="structure API" to="structure State" />
      <p>
        <code>structure</code> groups named fields. <code>deriving Interface</code> asks Omegyu to
        generate the method signatures and a type called <code>API.Impl</code>. That type tells you
        which functions you still need to implement.
      </p>
    </>,
  ),
  topic(
    'Read and write one field',
    <>
      <p>
        Solidity puts the field and its functions in the contract body. An unwritten integer reads
        as zero. The first increment stores one.
      </p>
      {solidity('Guide.sol', 'contract Counter is', 'contract CounterTest')}
      <p>
        In Lean, declare the stored fields together. <code>deriving Storage</code> gives you a
        layout and a way to access each field. Then fill in <code>API.Impl</code>.
      </p>
      <Listing name="Counter" from="structure State" to="def contract" />
      <p>
        Read <code>def impl : API.Impl where</code> as "define the implementation by filling in
        these fields." Each <code>:=</code> supplies a body. <code>State.store.value</code> selects
        the cell. <code>.load</code> reads it. The update after <code>do</code> reads, adds, and
        writes. Like checked arithmetic in Solidity 0.8, this addition reverts on overflow.
      </p>
      <aside>
        Click <strong>Edit</strong> in the Lean listing. Remove the line that implements{' '}
        <code>count</code>, then click <strong>Check</strong>. Lean reports the missing field. Click{' '}
        <strong>Rewind</strong> to restore it. Each editor checks its own copy of the full file.
      </aside>
    </>,
  ),
  topic(
    'Follow a call',
    <>
      <p>
        The first four bytes of calldata identify the method. This value is the selector. Choose a
        method to see what it does to a counter that already holds 7.
      </p>
      <Dispatch />
      <p>
        The last definition connects the methods to storage. The compiler takes{' '}
        <code>contract</code> as its input. You can inspect the selectors, ABI, and bytecode in the{' '}
        <Link to={filePath('Counter.json')}>counter artifact</Link>.
      </p>
      <Listing name="Counter" from="def contract" to="/--" />
    </>,
  ),
  topic(
    'What did Lean check?',
    <>
      <p>
        A getter that always returns zero still has the right return type. To rule it out, state
        that the getter returns the stored value for every caller and every starting state. The{' '}
        <Link to="/docs/contract-laws/">getter proof</Link> checks exactly that claim. A{' '}
        <Link to="/docs/gas-budgets/">gas budget</Link> checks a different property of the compiled
        method.
      </p>
      <p>
        Continue with a permission registry to see how keys select a storage cell. If you want to
        compare deployed contracts first, see <Link to="/docs/benchmarks/">size and gas</Link>.
      </p>
    </>,
  ),
];

export const Mappings = [
  topic(
    'Pick the keys',
    <>
      <p>
        Alice lets Bob spend until timestamp 10. Bob should have no voting rights, and another
        account's grant to Bob should have no effect on Alice. Use the principal, the operator, and
        the permission as three separate keys. Store one deadline at the end.
      </p>
      {solidity('Delegation.sol', '    mapping(', '    function grant')}
      <p>
        Read the Lean type from left to right. Each arrow takes one key. After the third key the
        result is a <code>U256</code>. The arrows here describe a mapping in storage.
      </p>
      <Listing name="Delegation" from="structure Registry" to="def impl" />
      <p>
        <code>deriving Storable</code> lets the registry live in storage, including inside a larger
        record. <code>Store.root</code> gives this instance a location. The underscore asks Lean to
        infer the type from <code>StoreOf Registry</code>.
      </p>
    </>,
  ),
  topic(
    'Write as the caller',
    <>
      <p>
        Take the first key from the caller. Otherwise Bob could grant himself permission on Alice's
        behalf.
      </p>
      {solidity('Delegation.sol', '    function grant', '    function allowed')}
      <p>
        In Lean, <code>caller</code> plays the role of <code>msg.sender</code>. The handler takes
        its argument types from the interface. The symbol <code>{'\u2254'}</code> writes a storage
        cell. The next line emits an event with the same keys.
      </p>
      <Listing name="Delegation" from="def impl" to="  allowed principal" />
      <p>
        Both address keys have the same type. Reversing them would still compile. The{' '}
        <Link to="/playground/?example=DelegationLaws">grant law</Link> checks which entry the
        installed method changes.
      </p>
    </>,
  ),
  topic(
    'Check the deadline',
    <>
      <p>
        Anyone can ask whether a grant is live. Use a strict comparison so the grant expires exactly
        at the deadline. A missing key reads zero and a zero expiry revokes a grant.
      </p>
      {solidity('Delegation.sol', '        return block.timestamp', '    }')}
      <Listing name="Delegation" from="  allowed principal" to="def contract" />
      <p>
        Read <code>{'\u2190'}</code> as "run this action and use its result here." The parentheses
        keep the storage read together. Compare that result with the current block timestamp.
      </p>
      <Expiry />
      <aside>
        Try time 10. Then switch to Vote and move back to 9. Bob still cannot vote. To run the calls
        yourself, deploy <Link to="/playground/?example=Delegation">Delegation</Link>. Use the same
        scope for both calls, then change its last byte.
      </aside>
    </>,
  ),
  topic(
    'Choose a lifetime and a layout',
    <>
      <p>
        A permission must survive the transaction that grants it. A reentrancy lock only needs to
        survive a call into another contract. The EVM provides persistent and transient storage for
        those two lifetimes. The same packing rules work in both.
      </p>
      <Listing name="ExplicitLayout" from="-- Offsets count" to="def record" />
      <p>
        <code>lifetime</code> starts in a named namespace. <code>batch</code> starts at slot 7 in
        transient storage. Both reuse the same two-field layout. <code>AtBit 128</code> fixes where
        the total begins inside each record. Other fields can take free space.
      </p>
      <p>
        Two fields in one region cannot claim the same bits. Try the
        <Link to="/docs/storage/#locate-each-field"> overlap exercise</Link> to fix both offsets and
        see Lean reject a conflict. A valid new layout can still be incompatible with data saved by
        a previous implementation.
      </p>
    </>,
  ),
];

export const SumTypes = [
  topic(
    'Find an impossible combination',
    <>
      <p>
        A treasury gives one voting seat to Alice and another to a committee. Alice signs directly.
        The committee has its own members and threshold. Both seats have a weight. Which fields
        belong to each one?
      </p>
      <Seat />
      <p>
        A Solidity <a href="https://docs.soliditylang.org/en/v0.8.33/types.html#enums">enum</a>{' '}
        names the two cases. Here is one common representation with a separate table for committees.
      </p>
      {solidity('Guide.sol', 'enum Kind')}
      <p>
        This struct can contain a signer address and a committee ID at the same time. The contract
        has to decide whether to ignore the extra field or reject the input. Solidity also lets you
        use separate functions for the two cases.
      </p>
    </>,
  ),
  topic(
    'Give each case its own fields',
    <>
      <p>
        In Lean, <code>inductive</code> introduces a set of alternatives. The lines starting with a
        vertical bar tell you how to construct one value. Start with <code>Member</code>.
      </p>
      <Listing name="Quorum" from="mutual" to="structure Ballot" />
      <ul>
        <li>
          <code>signer</code> takes an address and a weight. There is nowhere to put a committee ID.
        </li>
        <li>
          <code>committee</code> takes a whole council and a weight. It needs no signer address.
        </li>
        <li>
          <code>quorum</code> builds a council from a threshold and a list of members.
        </li>
      </ul>
      <p>
        This is a <strong>sum type</strong>. Each member is exactly one of the alternatives. The
        word <code>mutual</code> lets two definitions refer to each other. A council contains seats,
        and a seat can contain another council.
      </p>
      <p>
        The benefit applies to typed values inside the contract. A caller can still send malformed
        bytes. The <Link to="/docs/quorum/">voting example</Link> shows how clients encode this
        recursive policy for the ABI.
      </p>
    </>,
  ),
  topic(
    'Decide what still needs a check',
    <>
      <p>
        The type rules out mixed fields. It still admits a signer with weight zero or a threshold
        that nobody can reach. Check those conditions when the policy arrives.
      </p>
      <Listing name="Quorum" from="/-- Reject empty" to="/-- Count a signer" />
      <p>
        A <code>Fold</code> supplies one rule per case. It processes children first, so the quorum
        rule receives their results. <code>members.fold 0</code> starts a sum at zero.{' '}
        <code>fun part acc =&gt; pure (part + acc)</code> adds one result to the running sum. The
        last check rejects thresholds outside the available weight.
      </p>
      <aside>
        Delete the <code>committee</code> rule and click <strong>Check</strong>. Lean reports an
        incomplete fold. Restore it, then try a zero-weight signer in the
        <Link to="/playground/?example=Quorum"> voting contract</Link>. That policy reaches the
        constructor and fails at runtime.
      </aside>
    </>,
  ),
];
