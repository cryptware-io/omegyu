import { Link } from 'react-router';
import { Slot } from '../experiments';
import { TransferPolicy } from '../lessons';
import { Code } from '../code';
import { Listing, topic } from './topic';
import data from '../generated/sources.json';
import compiler from '../generated/checker.json';
export const Intro = [
  topic(
    'Write a contract in Lean',
    <>
      <p>
        Suppose you have an escrow. A buyer deposits tokens, then releases them to the seller. After
        the deadline, anyone can request a refund. How do you check that the refund always goes to
        the buyer, even if someone else requests it?
      </p>
      <p>
        With Omegyu, you write the payment code and the rule about its recipient in Lean. Lean is a
        programming language with a proof checker. You can ask it to verify that every successful
        settlement pays the right account, assuming the token transfers the requested amount. Omegyu
        compiles the payment code to Ethereum Virtual Machine (EVM) bytecode.
      </p>
      <p>
        Start with <Link to="/docs/first-contract/">Your first contract</Link> to deploy a counter
        in your browser. If you already use Solidity, follow
        <Link to="/docs/from-solidity/"> the same counter in both languages</Link> and work up to
        the <Link to="/docs/solidity/">escrow</Link>. You can read the examples without installing
        Lean.
      </p>
    </>,
  ),
  topic(
    'When does a check run?',
    <>
      <p>
        Consider three changes to the escrow. Which ones should prevent a build, and which ones
        should revert a transaction?
      </p>
      <dl className="terms">
        <dt>Someone leaves out a method</dt>
        <dd>
          The interface requires a settlement handler. Lean rejects an implementation with a missing
          field as soon as you check the file. A user can never call that incomplete implementation.
        </dd>
        <dt>Someone else tries to release the tokens early</dt>
        <dd>
          The contract learns who called it when the transaction runs. A <code>require</code> check
          then rejects a caller who is not the buyer. The EVM charges gas for this check.
        </dd>
        <dt>A developer refunds the caller instead of the buyer</dt>
        <dd>
          Both accounts have the right type. The{' '}
          <Link to="/docs/solidity/#prove-who-gets-paid">settlement theorem</Link> specifies who
          must get the refund. Change the code without changing the theorem and its proof fails. The
          proof costs no gas.
        </dd>
      </dl>
      <p>
        You decide which properties matter. A proof about a payment says nothing about its cost. For
        a separate check on the compiled code, <Link to="/docs/gas-budgets/">set a gas budget</Link>
        .
      </p>
    </>,
  ),
  topic(
    'Check and build in your browser',
    <>
      <ol>
        <li>
          Open the <Link to="/playground/?example=Counter">counter in the playground</Link> or the{' '}
          <Link to="/docs/first-contract/">first contract guide</Link>. In guides that show an
          excerpt, click <strong>Full file</strong> to see the rest.
        </li>
        <li>
          Click <strong>Check</strong> or press Ctrl+Enter (Cmd+Enter on macOS). Lean checks the
          entire file, including its proofs. Move the cursor into a proof to see the goals at that
          step.
        </li>
        <li>
          Expand <strong>Published build</strong> to inspect the interface, application binary
          interface (ABI), bytecode, and Keccak-256 hashes of a published contract.
        </li>
        <li>
          In the guide, click <strong>Edit</strong>. In <code>increment</code>, change{' '}
          <code>+= 1</code> to <code>+= 2</code>. Click <strong>Build</strong> to check and compile
          the draft. Compare the runtime hash with the published hash.
        </li>
        <li>
          To restore the example, select <strong>Rewind</strong> in the guide or Library. The
          playground saves each draft in your browser. Select <strong>Reset</strong> and then{' '}
          <strong>Discard</strong> to remove it.
        </li>
      </ol>
      <p>
        The browser checks one file at a time with Lean {compiler.version} and the{' '}
        <Link to="/artifacts/?file=imports.txt">published imports</Link>. Editing a contract leaves
        its imports in other examples unchanged. The first download is about{' '}
        {Math.ceil(compiler.bytes / 1e6)} MB. Use a desktop browser. For large files, expensive gas
        calculations, or changes across modules, use the local toolchain.
      </p>
      <p>
        Lean starts loading when you open any page, even on a metered connection. The progress bar
        tracks the compiler and its libraries. You can dismiss it without stopping the download.
        Type information for published examples loads separately. You can inspect a name while the
        compiler downloads.
      </p>
    </>,
  ),
  topic(
    'Find a definition',
    <>
      <p>
        Press Ctrl+K (Cmd+K on macOS) to search the guide, examples,{' '}
        <Link to="/source/">Library</Link>, and <Link to="/artifacts/">Artifacts</Link>. In a
        published Lean file, hover over a name to see its type. Select{' '}
        <strong>Go to definition</strong>, Ctrl-click the name (Cmd-click on macOS), or press F12.
        The editor jumps to a local declaration or opens another module in a new tab. To share a
        range in the Library, select the first line number, Shift-click the last, and select{' '}
        <strong>Copy link</strong>.
      </p>
      <p>
        Select <strong>Vim</strong> to start the Lean editors in normal mode. Pause on a name to
        inspect it or press <kbd>gd</kbd> to follow its definition. Moving the mouse lets you
        inspect another name without moving the cursor. Press <kbd>i</kbd> to insert text,
        Ctrl+Space for completions, and Esc to return to normal mode.
      </p>
    </>,
  ),
  topic(
    'Set up a checkout',
    <>
      <p>
        From the repository root, start the development shell. It provides Lean {data.toolchain},
        Lake, a C compiler, and Foundry. Build the example you intend to edit.
      </p>
      <Code
        name="Terminal"
        text={
          'git submodule update --init lean/native/gnark-crypto\nnix develop\njust build Examples.Access.ManagedLimit\njust check Examples/Access/ManagedLimit.lean'
        }
      />
      <p>
        If your machine already has the pinned Lean release and a working native toolchain, run{' '}
        <code>lake build Examples.Access.ManagedLimit</code> in the <code>lean/</code> directory.
        Open that directory in an editor with the Lean extension.
      </p>
    </>,
  ),
  topic(
    'Decide what to prove',
    <>
      <p>
        <strong>Contract behavior.</strong> Specify what a successful call must do. For example, a
        caller who changes a managed limit must have permission, and the contract must store the
        requested value. A <Link to="/docs/proofs/">handler law</Link> connects these requirements
        to the installed entry point.
      </p>
      <p>
        <strong>Compiler correctness.</strong> The <Link to="/docs/compiler/">compiler proofs</Link>{' '}
        relate the behavior of the source program to that of the emitted bytecode for every
        successful compilation under the stated assumptions. The{' '}
        <Link to="/docs/lifetime/">transaction theorem</Link> covers a funded deployment followed by
        calls that meet its assumptions.
      </p>
    </>,
  ),
];

export const First = [
  topic(
    'Read the interface',
    <>
      <p>
        In Lean, a <code>structure</code> is a record of named fields. Each field in{' '}
        <code>API</code> declares a public method. Its type follows the colon. For example,{' '}
        <code>count : View U256</code> declares a read-only method that returns a 256-bit unsigned
        integer. The <code>increment</code> method can write state. Its result type is{' '}
        <code>Unit</code>, so the ABI returns no data.
      </p>
      <Listing name="Counter" />
      <p>
        <code>deriving Interface</code> asks Lean to generate the signatures, a typed client, and an
        implementation record. Click <strong>Edit</strong> and remove the line that defines{' '}
        <code>increment</code> in <code>impl</code>. Click <strong>Check</strong>. Lean points out
        the missing method. Use <strong>Rewind</strong> to restore the file.
      </p>
    </>,
  ),
  topic(
    'Follow the storage write',
    <>
      <p>
        <code>structure State</code> holds one word. <code>deriving Storage</code> computes its
        layout and gives the handlers a reference to each field. New storage starts at zero.
      </p>
      <p>
        <code>def impl : API.Impl</code> names a value and gives its type. <code>:=</code> supplies
        the definition. The getter loads the stored value. In <code>increment</code>, the{' '}
        <code>do</code> block runs actions in order. Here <code>+= 1</code> reads the value, adds
        one with an overflow check, and writes the sum back.
      </p>
      <p>
        <code>impl.module.deployed</code> assembles the entry points and layout. This counter needs
        no constructor arguments. The layout argument tells the compiler to use the slots declared
        in <code>State</code>.
      </p>
    </>,
  ),
  topic(
    'Make a transaction',
    <>
      <ol>
        <li>
          Open the{' '}
          <Link to="/playground/?example=Counter" target="_blank" rel="noopener">
            counter playground
          </Link>{' '}
          in a new tab. Under <strong>Local EVM</strong>, select <strong>Deploy Counter</strong>.
          The published build is ready while Lean loads.
        </li>
        <li>
          Select <code>count()</code> and click <strong>Read</strong>. The initial value is 0.
        </li>
        <li>
          Select <code>increment()</code> and click <strong>Send</strong>. The receipt shows how
          much gas the transaction used. Read <code>count()</code> again. It returns 1.
        </li>
      </ol>
      <p>
        The playground runs <a href="https://github.com/wighawag/revm-wasm">revm-wasm</a> in your
        browser under Prague rules. It provides funded test accounts, so you can send transactions
        without a wallet. All examples in the same tab share a chain. Reloading the page clears the
        chain and keeps your drafts.
      </p>
    </>,
  ),
  topic(
    'Break the getter',
    <>
      <p>
        <code>count_reads</code> says that every call to <code>count</code> returns the stored
        number and leaves the state unchanged. <code>contract.handler API.count.sig</code> selects
        the implementation installed for that interface method. <code>State.read s</code> gives you
        the fields in the starting state.
      </p>
      <p>
        Read the equality as the claim and the part after <code>:=</code> as its proof. Lean can
        check this one with <code>rfl</code> because both sides reduce to the same result.
      </p>
      <aside>
        In the listing, click <strong>Edit</strong>. Replace the getter with{' '}
        <code>count := pure 0</code> and click <strong>Check</strong>. Zero has the right type but
        the proof fails for a general state. Changing the increment to 2 instead still passes. To
        catch that change you would need a law about the increment itself.
      </aside>
    </>,
  ),
  topic(
    'Compile the file',
    <>
      <p>
        Rewind any broken draft. Click <strong>Build</strong> under the counter to compile{' '}
        <code>Counter.contract</code>. Expand <strong>Draft build</strong> to inspect the ABI and
        bytecode. Select <strong>Download JSON</strong> to save the{' '}
        <Link to="/docs/artifacts/">artifact</Link>. To check the same source locally, select{' '}
        <strong>Download</strong>, save <code>Counter.lean</code> in the repository's{' '}
        <code>lean/</code> directory, and run these commands from that directory.
      </p>
      <Code
        name="Terminal in lean/"
        text={
          'lake build Omegyu.Dsl.Deriving.Interface Omegyu.Dsl.Packing\nlake env lean Counter.lean'
        }
      />
      <p>
        The permission registry below adds method arguments. Each group in parentheses names one or
        more arguments of the same type. In the <Link to="/docs/data-types/">next chapter</Link>,
        see how the registry uses <code>caller</code> to limit who can grant a permission.
      </p>
      <Listing name="Delegation" from="structure IDelegation" to="structure Registry" />
    </>,
  ),
];

const equivalents = [
  ['uint256', 'U256', 'Unsigned integer'],
  ['int128', 'I128', 'Signed integer'],
  ['bool', 'Bool', 'True or false'],
  ['address', 'Address', 'Account or contract'],
  ['bytes32', 'Bytes32', 'Exactly 32 bytes'],
  ['bytes', 'Bytes', 'Variable-length bytes'],
  ['uint64[]', 'Array U64', 'Variable-length array'],
  ['uint64[4]', 'Vector U64 4', 'Exactly four elements'],
  ['(address, uint256)', 'Address \u00d7 U256', 'A pair of values'],
  ['No return data', 'Unit', 'A method with no result'],
];

export const Types = [
  topic(
    'Choose a representation',
    <>
      <p>
        Start with a value you want to pass or store. In Lean, write the name first and the type
        after a colon. For example, <code>expiry : U256</code> names an unsigned 256-bit integer.
        The number is a bit width for integers and a byte count for fixed byte strings.
      </p>
      <table className="type-map">
        <caption>Common Solidity and ABI types in Omegyu</caption>
        <thead>
          <tr>
            <th>Solidity or ABI</th>
            <th>Omegyu</th>
            <th>Meaning</th>
          </tr>
        </thead>
        <tbody>
          {equivalents.map(([sol, lean, meaning]) => (
            <tr key={sol}>
              <td>{sol === 'No return data' ? sol : <code>{sol}</code>}</td>
              <td>
                <code>{lean}</code>
              </td>
              <td>{meaning}</td>
            </tr>
          ))}
        </tbody>
      </table>
      <p>
        The type also tells Lean what the value means. An address and a <code>U160</code> both fit
        in 160 bits. You still cannot pass the integer to a parameter that expects an address
        without a conversion. An address can be zero. Reject it explicitly when your contract needs
        a nonzero recipient.
      </p>
      <p>
        For a group of named values, declare a structure and add <code>deriving Value</code>. You
        can then pass the record to a method or return it to the caller.
      </p>
    </>,
  ),
  topic(
    'Read a method signature',
    <>
      <p>
        A registry lets one account authorize another until a deadline. Read the first method from
        left to right. Parentheses enclose the inputs. After the last colon comes the kind of call
        and its return type.
      </p>
      <Listing name="Delegation" from="structure IDelegation" to="structure Registry" />
      <ul>
        <li>
          <code>grant</code> takes three inputs. The operator is an account, the scope identifies a
          permission, and the expiry is a timestamp. The call can write state and has no return
          value.
        </li>
        <li>
          <code>allowed</code> takes three inputs too. The names <code>principal</code> and{' '}
          <code>operator</code> share the type <code>Address</code>. This read-only method returns a
          Boolean.
        </li>
      </ul>
      <p>
        In a call, put spaces between the function and its arguments. <code>f x y</code> applies{' '}
        <code>f</code> to <code>x</code> and <code>y</code>. In <code>f (g x) y</code>, the result
        of <code>g x</code> is the first argument of <code>f</code>. Use the same rule to read
        types. <code>Array U64</code> means an array whose elements have type <code>U64</code>.
      </p>
    </>,
  ),
  topic(
    'Read a record without a type annotation',
    <>
      <p>
        The escrow constructor fixes four terms for the life of a payment. Each field has a name.
        Callers receive the four values as an ABI tuple.
      </p>
      <Listing name="Escrow" from="structure Terms" to="structure IEscrow" />
      <p>
        The handlers have the type <code>IEscrow.Impl.Given Terms</code>, so <code>immutable</code>{' '}
        reads the record that the constructor installed in the deployed code. Once you give it the
        name <code>t</code>, Lean knows the types of <code>t.buyer</code> and <code>t.expiry</code>.
        You can use a dot to select either field.
      </p>
      <Listing name="Escrow" from="  fund amount :=" to="    require amount" />
      <p>
        The first check compares the caller to the buyer. The second compares the current block time
        to the deadline. The contract stops at the first failed check. A successful read alone makes
        neither promise.
      </p>
    </>,
  ),
  topic(
    'Name an expression or run an action',
    <>
      <p>
        A <code>do</code> block runs actions in order. Look at the first three lines of the
        settlement handler. There are two ways to give something a name.
      </p>
      <Listing name="Escrow" from="  settle := do" to="    held.ref" />
      <dl className="terms">
        <dt>Run an action now</dt>
        <dd>
          <code>let amount {'\u2190'} held.ref.load</code> reads storage at this step. The local
          name <code>amount</code> keeps the result even if the next operation clears the cell. You
          can type <code>&lt;-</code> for the arrow.
        </dd>
        <dt>Name an expression</dt>
        <dd>
          <code>let expired := t.expiry {'\u2264'} timestamp</code> names the comparison. You can
          refer to it more than once. It creates no storage field. The value depends on the block in
          which the handler runs.
        </dd>
      </dl>
      <p>
        This distinction matters when a calculation can fail.{' '}
        <code>let room {'\u2190'} cap - total</code> runs a checked subtraction immediately. If the
        total exceeds the cap, the handler stops there. With <code>:=</code>, the check runs when
        the expression is evaluated.
      </p>
    </>,
  ),
  topic(
    'Turn a mapping into a permission',
    <>
      <p>
        In a stored record, an arrow connects a mapping key to its value. Follow all three arrows to
        reach the expiry. To read or write it, put one key in each pair of square brackets.
      </p>
      <Listing name="Delegation" from="structure Registry" to="def contract" />
      <p>
        <code>caller</code> supplies the first key on a write, so you can only grant on your own
        behalf. The symbol <code>{'\u2254'}</code> writes the new deadline. The nested read in{' '}
        <code>allowed</code> uses an explicit principal. Try moving the clock in{' '}
        <Link to="/docs/mappings/#check-the-deadline">the permission example</Link>.
      </p>
      <p>
        Use <code>deriving Storable</code> to give a reusable record a packed storage
        representation. Use <code>deriving Storage</code> on the top-level state to choose roots and
        a layout. A mapping stays in storage. Expose a lookup method to return an individual value.
      </p>
    </>,
  ),
  topic(
    'Choose a collection or an alternative',
    <>
      <p>
        Use <code>List U64</code> or <code>Array U64</code> for a variable number of elements. Both
        encode as <code>uint64[]</code>. Use <code>Vector U64 4</code> to require exactly four. Nest
        the types for a matrix, as in <code>Array (Array U64)</code>.
      </p>
      <p>
        Use a pair when you need both values. For a result of type <code>Bool &times; U32</code>,
        write <code>return (true, 0)</code>. Read the components as <code>answer.fst</code> and{' '}
        <code>answer.snd</code>.
      </p>
      <p>
        When you need one of several alternatives, use <code>inductive</code>. A voting seat can
        hold an address or a committee. Each alternative has its own fields. The{' '}
        <Link to="/docs/sum-types/">voting seat example</Link> shows how to handle both cases and
        reject zero weights.
      </p>
    </>,
  ),
  topic(
    'Use ordinary Lean notation',
    <>
      <p>
        Now read a helper from an ERC-4626 vault. Start with <code>withdraw</code>. The interface
        supplies its parameter and return types. <code>fun assets receiver owner =&gt;</code> names
        the three inputs. The code gets a quote, processes the withdrawal, and returns the shares
        burned.
      </p>
      <Listing name="Vault" from="def withdraw (v" to="def impl (v" />
      <p>
        The last helper, <code>capacity</code>, uses <code>if</code> twice. The outer condition
        depends on the receiver and shares, so the EVM evaluates it. The inner condition uses a Lean
        Boolean, <code>inShares</code>. It selects which result to return when you build the method.
      </p>
      <p>
        Use <code>Formula [U256, U256] U256</code> for a pure calculation with two inputs.{' '}
        <code>Action [Address] U256</code> can also read storage. When the interface already gives
        the signature, reuse it with <code>IERC4626.withdraw.Handler</code>. Use{' '}
        <code>IERC20.transfer.On State</code> for a helper that also takes a store.
      </p>
      <p>
        These types describe code that runs in every contract. Code that reads the value its
        contract's constructor installed names that value's type:{' '}
        <code>Action.Given Config [Address] U256</code> or{' '}
        <code>IERC4626.withdraw.Handler.Given Config</code>. Lean then accepts the code only in a
        contract whose constructor returns a <code>Config</code>.
      </p>
    </>,
  ),
];

export const Storage = [
  topic(
    'Choose how long to keep a value',
    <>
      <p>
        Use persistent storage for a running total that spans transactions. Use transient storage
        for a subtotal that later calls in the same transaction can read. The EVM clears transient
        storage when the transaction ends. In this example, both fields use the same{' '}
        <code>Totals</code> record.
      </p>
      <Listing name="ExplicitLayout" />
    </>,
  ),
  topic(
    'Locate each field',
    <>
      <ul>
        <li>
          <code>count</code> occupies the low 64 bits. <code>AtBit 128 U128</code> places the total
          in bits 128 through 255. The intervening 64 bits stay free.
        </li>
        <li>
          <code>AtNamespace</code> chooses a named persistent base. <code>AtSlot 7</code> chooses
          the numeric slot for the transient instance. The same slot number in different regions
          describes distinct cells.
        </li>
        <li>
          Inside a nested record, slot offsets are relative to its containing record. A child field
          at offset 0 in a parent field at 40 starts at 40. Automatic placement accounts for
          explicitly reserved fields.
        </li>
      </ul>
      <Slot />
      <p>
        The diagram holds <code>count</code> at bit 0. Set the offset of <code>total</code> to 32.
        Both fields now claim bits 32 through 63. To reproduce this in the editor, first fix{' '}
        <code>count</code> in place with <code>count : AtBit 0 U64</code>. Change{' '}
        <code>AtBit 128</code> to <code>AtBit 32</code> and click <strong>Check</strong>. Lean
        rejects the overlapping ranges. With an unannotated <code>count</code>, the layout can move
        that field to make room. If automatic checking cannot establish a valid custom placement,
        you can supply the proof yourself.
      </p>
    </>,
  ),
  topic(
    'Pack nested values',
    <>
      <p>
        <code>deriving Value</code> supplies a value representation. <code>deriving Storable</code>{' '}
        derives the storage representation, including packing. <code>deriving Storage</code> gives
        the state its roots. The same placement rules apply to persistent and transient fields.
      </p>

      <p>
        Automatic placement keeps each scalar in one word. Four sequential <code>U64</code> elements
        fit in one word. Each inner array in <code>Array (Array U64)</code> owns its length and
        packed elements. A new inner array starts its own sequence.
      </p>
      <p>
        Omegyu applies the same placement rules to products, alternatives, and nested records. For
        recursive structures, see{' '}
        <Link to="/docs/quorum/">how a nested council stores its nodes</Link>. Reordering fields can
        change existing offsets.
      </p>
    </>,
  ),
  topic(
    'Compose layouts',
    <>
      <p>
        <code>module.deployed</code> takes the slots of the fields your code touches, including
        constructor writes. A new component can bring its own annotated fields. To preserve
        declarations for unused fields too, pass <code>(layout := .extend State.layout)</code>. The
        remaining components keep their own placements. With{' '}
        <code>(layout := .use State.layout)</code>, supply the complete layout yourself. Both forms
        check for conflicting placements and overlapping ranges.
      </p>
    </>,
  ),
  topic(
    'Limit callback permissions',
    <>
      <p>
        Keep intermediate results in local variables. If a callback needs authorization from another
        call frame, store that permission in transient storage before making the external call. The
        callback must verify the caller and consume the permission. Clear any unused permission when
        the operation ends so that a later call in the same transaction cannot reuse it.
      </p>
      <aside>
        Layout checks cover declared fields. For hashed keys, the proof also assumes that the
        hash-derived locations in use are distinct.
      </aside>
    </>,
  ),
];

export const Composition = [
  topic(
    'Separate reads from managed writes',
    <>
      <p>
        Anyone can read <code>limit</code>. To change it, the caller needs permission from the
        access manager. <code>AccessManaged.managed</code> applies this rule to{' '}
        <code>setLimit</code> when it installs the handlers in <code>impl.module</code>.
      </p>
      <Listing name="ManagedLimit" />
    </>,
  ),
  topic(
    'Choose which writes to protect',
    <>
      <p>
        Without a second argument, <code>AccessManaged.managed impl.module.behind</code> protects
        all writes, including methods you add later. The <code>restricted</code> list in this
        example names the setter. The policy checks the original caller and selector with the
        authority before that handler runs. Views stay public.
      </p>
      <p>
        To accept public requests too, add a second operation. This example reuses the first
        interface and its handlers. It combines them with a public method that logs a request.
      </p>
      <Listing name="Requests" from="structure IRequests" to="end Examples.ManagedLimit.Requests" />
      <p>
        Each nonpayable or payable method must appear on exactly one side of an explicit policy.
        Lean rejects missing assignments, views, foreign signatures, and conflicting choices. Put
        the methods in either one interface or several. The check runs on their assembled module.
      </p>
    </>,
  ),
  topic(
    'Prove that a request preserves storage',
    <>
      <p>
        The request must succeed for every caller, log the caller and value, and preserve every
        storage cell. Making this route consult the manager would break that guarantee.
      </p>
      <Listing name="RequestLaws" from="theorem request" to=" := by" />
    </>,
  ),
  topic(
    'Initialize once',
    <>
      <p>
        A part is a module behind the constructor that sets it up. The managed limit is a part that
        takes one authority address. <code>limit.deployed</code> runs the setup in the contract's
        constructor. <code>limit.proxied</code> installs the same setup as an initializer that runs
        once, and reserves the proxy slots. Initialize the proxy atomically at deployment.
        Implementation storage and proxy storage are separate.
      </p>
      <p>
        Join parts with <code>++</code>. The joined constructor takes each part's arguments in
        order. When parts share arguments, route them with <code>.on</code>. Here, the contract
        takes the administrator and the initial supply once. The token receives both, and{' '}
        <code>Ownable</code> receives the administrator.
      </p>
      <Listing name="ManagedToken" from="/-- The token, its owner" to="end Examples.ManagedToken" />
      <p>
        Write a custom constructor with the same parameters as an ordinary handler, and put a module
        behind it. Name the cell that the constructor sets up with <code>.once</code>. A contract
        then rejects a second part that is set up at the same cell. This approval takes two
        addresses.
      </p>
      <Listing name="Release" from="def approve" to="def authorizeUpgrade" />
      <p>
        Choose who can authorize an upgrade. Use <code>UUPS.owned</code> for an owner policy or
        supply your own authorization check. Before approving an upgrade, verify that the new
        implementation can read the existing storage layout.
      </p>
    </>,
  ),
];

export const Calls = [
  topic(
    'Restrict a destination',
    <>
      <p>
        To hash a message twice, <code>DoubleHash</code> calls the SHA-256 precompile at address 2
        twice. Use <code>.restrict</code> to rule out all external calls. Pass a runtime policy to
        allow specific calls. Here, only read-only calls to address 2 are allowed.
      </p>
      <Listing name="DoubleHash" />
      <p>
        Lean checks every branch, including the code that runs after each call. The constructor has
        its own policy. By default, it can't call out. If Lean can't infer the destination, supply
        the evidence with <code>proof :=</code>.
      </p>
    </>,
  ),
  topic(
    'Control incoming and outgoing calls',
    <>
      <p>
        Access management controls who may enter a write method. An external-effects restriction
        controls what the method may invoke. For a contract that holds assets, check both policies.
        Identify each outbound call by its typed signature, destination, value, and call convention.
      </p>
    </>,
  ),
  topic(
    'Read the token address from the constructor',
    <>
      <p>
        Anyone can relay a claim to the <Link to="/docs/library/">airdrop</Link>. Only the token set
        at deployment can receive a call. The airdrop can call <code>transfer</code> on that token
        with zero ether.
      </p>
      <Listing name="Airdrop" from="def contract" to="-- Bound every claim" />
      <p>
        The policy takes the same <code>Config</code> record as the handler. Lean checks all
        branches, including calls with a gas cap. Try changing the destination, method, value or
        token amount to see which checks the policy covers.
      </p>
      <TransferPolicy />
      <p>
        A constructor can have its own permission. The vault uses <code>init :=</code> to read the
        asset's decimals when it deploys. The runtime can then call only the two payment methods on
        that asset.
      </p>
      <Listing name="Vault" from="def contract : RestrictedContract" to="open Compile Evm.Gas" />
    </>,
  ),
  topic(
    'Override the policy for one method',
    <>
      <p>
        A wallet displays a default token and lets the user pick a second token. Each query needs a
        different set of permissions.
      </p>
      <Listing name="TokenReader" from="structure Balances" to="end Examples.TokenReader" />
      <p>
        The general rule lets <code>balance</code> read the token set at deployment. Each{' '}
        <code>.on</code> rule replaces that permission for one method. The first parameter is the
        same immutable value as in the general rule. The remaining parameters follow the method's
        declaration order.
      </p>
      <p>
        Each successful token query returns one word. If a query reverts, the reader forwards the
        token's error data, which can be longer. In a <code>.replies</code> row, use the largest
        response in 32-byte words, including errors. Add the gas the token spends separately.
      </p>
      <ul>
        <li>
          <code>spendable</code> ignores the default token. It can read the balance and allowance
          only on the selected token. It returns the smaller of the two amounts.
        </li>
        <li>
          <code>balances</code> uses <code>&#x222A;</code> to allow <code>balanceOf</code> on both
          tokens. Each permission pairs a destination with the methods you allow there.
        </li>
      </ul>
      <p>
        Change <code>fun _ token _ _</code> to <code>fun _ _ token _</code> and click{' '}
        <strong>Check</strong>. The rule now authorizes the owner's address. Lean rejects the call
        to <code>balanceOf</code> because the handler still calls the token.
      </p>
      <p>
        Each method can have only one override. Return <code>{'{}'}</code> to forbid all external
        calls in that method. The policy limits where calls go. A token can still report a false
        balance.
      </p>
      <p>
        A <code>RestrictedContract</code> keeps the proof in <code>contract.restricted</code>. The
        next two theorems use it to show which responses can affect each query. Both assume the two
        worlds agree on which accounts have code.
      </p>
      <Listing name="TokenReaderLaws" from="theorem spendable_frame" to="/-- The selected token" />
    </>,
  ),
  topic(
    'Limit the gas you forward',
    <>
      <Listing name="Wrapped" from="  withdraw amount :=" to="def certified" />
      <p>
        The withdrawal uses <code>.withStipend 20_000</code> to forward at most 20,000 gas,
        including the value stipend. The EVM can forward less. If the transfer fails,{' '}
        <code>withdraw</code> reverts. You can also set a gas policy on typed external calls. State
        what you assume the receiver does with the gas it actually receives.
      </p>
    </>,
  ),
  topic(
    'State the trust boundary',
    <>
      <p>
        For a token transfer, say which token is trusted to move balances and which failures revert
        the operation. A successful return alone does not establish that payment occurred. Include
        any callbacks or reentrant calls when specifying the behavior of the external world.
      </p>
    </>,
  ),
];

export const Proofs = [
  topic(
    'Write the claim before the proof',
    <>
      <p>
        Start with a rule you can falsify. If a withdrawal succeeds, the remaining balance and the
        amount paid must add up to the original balance. A program that always returns the original
        balance breaks this rule.
      </p>
      <Listing name="Withdraw" />
      <p>
        <code>paid</code> names the success hypothesis. Unfolding the function reveals the guard. In
        the true branch, the equality determines <code>left</code> and the guard lets us cancel
        subtraction. In the other branch, a rejection cannot equal a payment.
      </p>
      <p>
        In the <Link to="/playground/?example=Withdraw">playground</Link>, change the success result
        to <code>some balance</code> and check the file again. The definition still has the right
        type. Its proof fails. This exercise models arithmetic on natural numbers. A contract law
        must also refer to an installed method.
      </p>
    </>,
  ),
  topic(
    'Check the dispatch table',
    <>
      <p>
        Could a second setter bypass the access manager? First check every way into the{' '}
        <Link to="/docs/composition/">managed limit</Link>. The contract exposes exactly the methods
        in its two interfaces.
      </p>
      <Listing name="LimitLaws" from="theorem public_api" to="/-- The installed setter" />
      <p>
        <code>Compile.Dispatch</code> checks the method signatures, including mutability, and the
        selectors in the lowered dispatch table. <code>++</code> joins the two lists of methods. Add
        a reset method without updating the declared interfaces and this proof fails.
      </p>
    </>,
  ),
  topic(
    'Prove a postcondition',
    <>
      <p>
        A list of entry points tells you which method can run. A postcondition tells you what
        callers can rely on when it succeeds. Start with the getter.
      </p>
      <Listing name="LimitLaws" from="theorem read" to="/-- A successful update" />
      <p>
        The setter has a stronger obligation. It must store the requested limit and obtain
        authorization for this call. The write must preserve the manager and the flag that tracks
        scheduled operations.
      </p>
      <Listing name="LimitLaws" from="theorem changed" to=" := by" />
      <p>
        The library theorem <code>authorized</code> covers the access check. The proof for the
        setter relies on the configured authority. You still need to review the policy that the
        authority enforces.
      </p>
      <Code name="Terminal in lean/" text="lake build Examples.Access.ManagedLimit.Laws" />
      <aside>
        Try making the setter store zero. This is still a valid program. The proof fails because the
        setter must store the requested value for every <code>x</code>.
      </aside>
    </>,
  ),
];
