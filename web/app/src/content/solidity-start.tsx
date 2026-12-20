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
        The Solidity and Lean counters expose the same function signatures. A client can call{' '}
        <code>count()</code> and <code>increment()</code> on either contract without changing how it
        encodes calldata or decodes return data.
      </p>
      {solidity('Guide.sol', 'interface ICounter', 'contract Counter')}
      <p>
        Each field in <code>API</code> corresponds to a function in <code>ICounter</code>. Use{' '}
        <code>View U256</code> for a read-only function that returns a <code>uint256</code> and{' '}
        <code>Call Unit</code> for a nonpayable function with no return data.
      </p>
      <Listing name="Counter" from="structure API" to="structure State" />
      <p>
        <code>deriving Interface</code> generates the function signatures and the implementation
        type <code>API.Impl</code>. Lean requires a function body for each field.
      </p>
    </>,
  ),
  topic(
    'Read and write one field',
    <>
      <p>
        In this Solidity contract, <code>value</code> is the first state variable and occupies slot
        0. The first call to <code>increment()</code> changes its value from 0 to 1.
      </p>
      {solidity('Guide.sol', 'contract Counter is', 'contract CounterTest')}
      <p>
        Omegyu derives the slot from the field's fully qualified name,{' '}
        <code>Counter.State.value</code>. The function ABI is the same, but the slot differs. When
        reading storage directly, use <code>storageLayout</code> in the{' '}
        <Link to={filePath('Counter.json')}>Counter artifact</Link>.
      </p>
      <Listing name="Counter" from="structure State" to="def contract" />
      <p>
        The getter reads the slot with <code>State.store.value.load</code>. The update{' '}
        <code>State.store.value += 1</code> uses checked arithmetic. As in Solidity 0.8, overflow
        reverts with <code>Panic(0x11)</code>.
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
        The dispatcher reads the first four bytes of calldata as the function selector. Select a
        function to inspect its calldata, return data, and effect on a counter initialized to 7.
      </p>
      <Dispatch />
      <p>
        <code>impl.module.deployed</code> combines the function implementations and storage layout
        into the <code>Contract</code> that the compiler accepts. The{' '}
        <Link to={filePath('Counter.json')}>build artifact</Link> contains the ABI and bytecode.
      </p>
      <Listing name="Counter" from="def contract" to="/--" />
    </>,
  ),
  topic(
    'What did Lean check?',
    <>
      <p>
        <code>View U256</code> constrains the function's effects and return type. A getter that
        always returns zero satisfies that signature. The{' '}
        <Link to="/docs/contract-laws/">getter proof</Link> establishes that the result equals the
        stored value for every caller and initial state.
      </p>
      <p>
        To bound the cost of a call, <Link to="/docs/gas-budgets/">set a gas budget</Link>. For
        measurements of the Solidity and Lean implementations, compare their{' '}
        <Link to="/docs/benchmarks/">size and gas</Link>.
      </p>
    </>,
  ),
];

export const Mappings = [
  topic(
    'Pick the keys',
    <>
      <p>
        The registry maps each combination of principal, operator, and permission to an expiry
        timestamp. For example, Alice can authorize Bob to spend until timestamp 10 without granting
        him voting rights.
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
        A voting seat has a weight and identifies either a signer or a committee. A signer needs an
        address. A committee needs a list of members and an approval threshold.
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
