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
        Imagine an escrow that holds tokens for a buyer. The buyer calls <code>fund</code> to
        deposit tokens and <code>settle</code> to release them. Both methods call the token. What
        happens if it calls back before the payment finishes?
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
        In Solidity you attach <code>guarded</code> to both function declarations. In Omegyu,{' '}
        <code>.around</code> wraps a group of methods. The standard <code>Lock.mutations</code>{' '}
        policy wraps every write method in this module, including a new write method you might add
        later.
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
        A lock prevents nested writes. It says nothing about who can start the first call. For
        funding, require the buyer and a live agreement. Reject a zero deposit.
      </p>
      {solidity('Escrow.sol', '    function fund', '    function settle')}
      <p>
        Read <code>let t</code> as "get the terms for this escrow." The constructor fixed those
        terms at deployment. Each <code>require</code> names the error to return. Only after all
        three checks pass does the method credit the deposit.
      </p>
      <Listing name="Escrow" from="  fund amount :=" to="  settle :=" />
      <p>
        If many contracts delegate decisions to the same authority, see
        <Link to="/docs/composition/"> access control</Link>. That example marks just the setter as
        restricted and keeps the getter public.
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
        Start at the last line. <code>collect</code> chooses <code>.caller</code> as the source and{' '}
        <code>self</code> as the recipient. That selects the first branch of <code>match</code>.
        Settlement uses the other branch to pay the seller or refund the buyer. If the token returns
        false, the helper reverts the whole operation.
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
        The policy is a function of the record that the constructor installed, which is the one the
        handlers read with <code>immutable</code>. Lean infers its type, so <code>terms.token</code>{' '}
        needs no annotation. Lean checks the installed methods and their helpers. The constructor
        has no permission to call out.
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
        This Solidity test checks a fresh counter and checks it again after one increment. Both
        assertions pass even if the getter silently caps its answer at one.
      </p>
      {solidity('Guide.sol', 'contract CounterTest', '// A flat representation')}
      <Witness />
      <p>
        Fuzzing can find that counterexample by exploring more inputs or sequences of calls. A
        passing fuzz run tells you about the cases it tried. To cover every starting state, write
        down a property and prove it. Solidity also supports formal tools such as the
        <a href="https://docs.soliditylang.org/en/v0.8.33/smtchecker.html"> SMTChecker</a>. Here you
        write the contract and the proof in the same Lean file.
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
        This theorem concerns a source handler. The{' '}
        <Link to="/docs/compiler/">compiler guarantees</Link> explain when its result carries over
        to deployed bytecode. The
        <Link to="/docs/proofs/"> withdrawal example</Link> shows how to reason about a method that
        changes balances and calls another contract.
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
        Suppose your test records {gas(first.used)} gas for the first <code>increment()</code>. A
        second transaction calls exactly the same code and uses {gas(again.used)}. Which number
        should go in a budget?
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
