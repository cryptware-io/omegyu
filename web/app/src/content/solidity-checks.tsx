import { Link } from 'react-router';
import { filePath } from '../catalog';
import { GasLimit, Reentry, Witness } from '../lessons';
import trace from '../generated/trace.json';
import { solidity } from './parallel';
import { Listing, topic } from './topic';

export const Modifiers = [
  topic(
    'Wrap the method body',
    <>
      <p>
        Both <code>fund</code> and <code>settle</code> call the ERC-20 token. A shared reentrancy
        lock prevents the token from calling back into either function during a transfer.
      </p>
      <Reentry />
      <p>
        The Solidity{' '}
        <a href="https://docs.soliditylang.org/en/v0.8.33/contracts.html#function-modifiers">
          modifier
        </a>{' '}
        uses <code>_</code> for the method body. It sets a transient flag before the body and clears
        it afterward. A revert rolls back the write.
      </p>
      {solidity('Settlement.sol', '    bool private transient', '    function collect')}
      <p>
        In Solidity, apply <code>guarded</code> to each function. In Omegyu, apply{' '}
        <code>.around Lock.mutations</code> to the module. The policy covers every write function,
        including functions you add later.
      </p>
      <Listing name="Escrow" from="def contract" to="    |>.restrict" />
      <p>
        The lock covers both entry points. A callback from <code>fund</code> into{' '}
        <code>settle</code> sees the same flag. Read methods remain available. Clearing the flag on
        success lets another payment run later in the same transaction.
      </p>
    </>,
  ),
  topic(
    'Decide who may enter',
    <>
      <p>
        The escrow checks authorization separately from reentrancy. Only the buyer can fund the
        escrow. The deposit must be positive and the deadline must be in the future.
      </p>
      {solidity('Escrow.sol', '    function fund', '    function settle')}
      <p>
        <code>immutable</code> reads the terms that the constructor embedded in the runtime
        bytecode. Each <code>require</code> specifies a custom error. The escrow credits the deposit
        only after all three checks pass.
      </p>
      <Listing name="Escrow" from="  fund amount :=" to="  settle :=" />
      <p>
        To share an authority across contracts, configure an{' '}
        <Link to="/docs/composition/">access manager</Link>.
      </p>
    </>,
  ),
  topic(
    'Call the token',
    <>
      <p>
        The buyer must have approved the escrow to spend the tokens. In Solidity, casting the target
        to <code>Asset</code> tells the compiler how to encode the call. Check the returned Boolean.
      </p>
      {solidity('Settlement.sol', '    function collect', '    function pay')}
      <p>
        In Omegyu, <code>IERC20.Handle.mk asset</code> pairs an address with the ERC-20 interface.{' '}
        <code>token.transferFrom</code> takes the owner, recipient, and amount.{' '}
        <code>token.transfer</code> spends the escrow's own funds.
      </p>
      <Listing name="Settlement" from="def pay " to="def surface" />
      <p>
        <code>collect</code> transfers tokens from <code>.caller</code> to <code>self</code>.
        Settlement transfers tokens from the escrow to the seller or buyer. If the token returns{' '}
        <code>false</code>, the helper reverts the operation.
      </p>
      <aside>
        An interface describes the call format. A token could return true without transferring the
        full amount. The settlement proof states explicitly what it assumes about the token.
      </aside>
    </>,
  ),
  topic(
    'Limit outgoing calls',
    <>
      <p>
        The escrow can call <code>transferFrom</code> to collect a deposit and <code>transfer</code>{' '}
        to pay the seller or refund the buyer. Both calls must go to the token set at deployment and
        carry zero ether.
      </p>
      <Listing name="Escrow" from="def contract" to="end Examples.Escrow" />
      <p>
        The policy reads <code>terms.token</code> from the same immutable record as the handlers.
        Lean checks the permitted destinations, selectors, and call values for each function and its
        helpers. The constructor cannot make external calls.
      </p>
      <p>
        Remove <code>IERC20.transfer.sig</code> and its preceding comma, then click
        <strong> Check</strong>. The payment to the seller now exceeds the declared permissions. See{' '}
        <Link to="/docs/calls/">external calls</Link> for gas caps and error handling.
      </p>
    </>,
  ),
];

export const ContractLaws = [
  topic(
    'What do two assertions tell you?',
    <>
      <p>
        This Solidity test calls <code>count()</code> after deployment and after one increment. A
        getter that caps the stored value at 1 passes both assertions and gives the wrong result at
        2.
      </p>
      {solidity('Guide.sol', 'contract CounterTest', '// A flat representation')}
      <Witness />
      <p>
        A fuzzer can find this counterexample by calling <code>increment()</code> twice. To verify
        the getter for every starting state, state its postcondition and prove it. Solidity provides
        the <a href="https://docs.soliditylang.org/en/v0.8.33/smtchecker.html">SMTChecker</a>. In
        Omegyu, the contract and the proof share the same Lean definitions.
      </p>
    </>,
  ),
  topic(
    'State the rule in words',
    <>
      <p>
        For any caller and starting state, calling the installed getter succeeds, returns the stored
        counter value, and leaves the whole state unchanged.
      </p>
      <Listing name="Counter" from="theorem count_reads" to="end Counter" />
      <ol>
        <li>
          <code>theorem</code> names the claim. The two parameters stand for any call context{' '}
          <code>c</code> and any starting state <code>s</code>. You never pick particular values for
          them.
        </li>
        <li>
          On the left of <code>=</code>, <code>contract.handler API.count.sig</code> finds the
          installed getter by its interface signature. <code>run</code> takes the method arguments,
          then the context and state. This getter takes no method arguments.
        </li>
        <li>
          On the right, <code>.ok</code> means success. The first item in the pair is the stored
          number. The second is the original state <code>s</code>.
        </li>
        <li>
          After <code>:=</code> comes the proof. Here <code>rfl</code> asks Lean to check that both
          sides compute to the same expression even with <code>c</code> and <code>s</code> still
          unknown.
        </li>
      </ol>
      <p>
        The Lean kernel checks this reasoning when it checks the file. The EVM pays for the getter.
        It executes no proof steps and stores no test cases.
      </p>
    </>,
  ),
  topic(
    'Make a change the type allows',
    <>
      <p>
        Click <strong>Edit</strong> below. Replace <code>State.store.value.load</code> with{' '}
        <code>pure 0</code> and click <strong>Check</strong>. The return type is still correct. The
        failure points to the proof because the stored value could be nonzero.
      </p>
      <Listing name="Counter" from="def impl" to="end Counter" />
      <p>
        Click <strong>Rewind</strong>. This time change <code>+= 1</code> to <code>+= 2</code>. The
        proof still passes. The getter reads the right value even when the writer stores the wrong
        one. You need a second property to specify the update.
      </p>
      <p>
        The <Link to="/docs/compiler/">compiler guarantees</Link> specify when this property of the
        source handler applies to the deployed bytecode. For a method that updates storage and calls
        a token contract, see the{' '}
        <Link to="/docs/solidity/#prove-who-gets-paid">escrow settlement proof</Link>.
      </p>
    </>,
  ),
];

const gas = new Intl.NumberFormat('en-US').format;
const { first, again } = trace;
export const GasBudgets = [
  topic(
    'Measure one transaction',
    <>
      <p>
        On Omegyu's Prague EVM, the first <code>increment()</code> transaction uses{' '}
        {gas(first.used)} gas and the second uses {gas(again.used)}. Both receipts include intrinsic
        gas. The function budget covers execution gas only.
      </p>
      <dl className="counts">
        <div>
          <dt>First execution</dt>
          <dd>{gas(first.gross)}</dd>
        </div>
        <div>
          <dt>Transaction and calldata</dt>
          <dd>+ {gas(first.intrinsic)}</dd>
        </div>
        <div>
          <dt>First receipt</dt>
          <dd>{gas(first.used)}</dd>
        </div>
      </dl>
      <p>
        The first write changes a zero slot to one. The next changes one to two, which costs less.
        The second call uses {gas(again.gross)} execution gas. See the{' '}
        <Link to="/docs/execution/">instruction trace</Link> to find the difference at{' '}
        <code>SSTORE</code>. Neither transaction gets a refund.
      </p>
    </>,
  ),
  topic(
    'Find an upper bound',
    <>
      <p>
        Start with the compiled code. The analyzer follows branches and accounts for the stack,
        memory, and storage accesses. For this method it finds an upper bound of
        <strong> {gas(first.bound.gas)} execution gas</strong>. That covers both calls. You can set
        a limit above that number to leave room for future changes.
      </p>
      <GasLimit />
      <p>
        Choose {gas(first.bound.gas - 1)}. Both measured calls still fit, but the certificate needs
        one more unit. A conservative bound can exceed the most expensive run you have observed.
        Exceeding a budget during certification does not establish that any particular transaction
        would run out of gas.
      </p>
    </>,
  ),
  topic(
    'Make Lean enforce the limit',
    <>
      <p>
        <code>certify_contract</code> checks your limits when Lean checks the declaration.{' '}
        <code>.method</code> selects the interface method. <code>.total</code> includes execution in
        child calls. The counter has none. Transaction overhead stays separate.
      </p>
      <Listing name="CounterBudget" from="def certified" to="end Counter" />
      <ol>
        <li>
          Click <strong>Check</strong>. The published limit passes.
        </li>
        <li>
          Click <strong>Edit</strong>. Change <code>22_227</code> to <code>22_226</code>. The
          underscores only separate digits.
        </li>
        <li>
          Click <strong>Check</strong> again. Compare the declared and inferred gas in the error.
          Restore the limit or reduce the cost of the implementation.
        </li>
      </ol>
      <p>
        The certificate pairs the compiled program with evidence for the bounds. The analysis also
        infers a peak of {first.bound.memory} memory words and {first.bound.stack} stack words. It
        checks the other routes even though you only set a limit for one. Inspect the{' '}
        <Link to={filePath('Counter.json')}>published artifact</Link> or read how the{' '}
        <Link to="/docs/resources/">resource theorems</Link> relate the limits to execution.
      </p>
    </>,
  ),
  topic(
    'Account for other contracts',
    <>
      <p>
        The escrow calls a token. You might know how much gas the escrow itself needs without
        knowing how much the token will use.
      </p>
      <ul>
        <li>
          Use <code>.plusCalls n</code> to bound the local work by <code>n</code>. The total also
          includes the gas used by the external calls.
        </li>
        <li>
          Give each external call a gas cap when the callee must stay within a fixed allowance. The
          call can fail if the callee needs more.
        </li>
        <li>
          If you know which implementation runs at the token address, link its certificate. The
          resulting bound relies on that implementation assumption.
        </li>
      </ul>
      <p>
        The vault uses the third approach. It sets total budgets for deposits and withdrawals with
        the standard Token as its asset.
      </p>
      <Listing name="Vault" from="def budgets" to="end Omegyu.Std.Vault" />
      <p>
        Follow the <Link to="/docs/linked-contracts/">deposit calculation</Link> to see where each
        charge comes from. For input-dependent work such as hashing bytes, see the
        <Link to="/docs/resources/"> message-length example</Link>.
      </p>
    </>,
  ),
];
