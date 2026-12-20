import { Link } from 'react-router';
import { Terminal } from '../code';
import { Example, topic } from './section';
import data from '../generated/index.json';
import compiler from '../generated/checker.json';

const Intro = [
  topic(
    'Write a contract in Lean',
    <>
      <p>
        Omegyu compiles Lean contracts to EVM bytecode. Define the ABI, storage layout, and
        functions in Lean, then state the properties each function must satisfy. Lean checks the
        proofs at build time. The proofs add no instructions to the deployed contract.
      </p>
      <p>
        In the <Link to="/docs/solidity/">ERC-20 escrow</Link>, only the buyer can call{' '}
        <code>settle()</code> before expiry. At or after expiry, anyone can call it. The settlement
        proof shows that a successful call pays the seller before expiry and refunds the buyer
        otherwise, assuming the token transfers the requested amount.
      </p>
      <p>
        <Link to="/docs/from-solidity/">Compare the same contract in Solidity and Lean</Link> or{' '}
        <Link to="/docs/first-contract/">deploy it in your browser</Link>. Both guides use a counter
        with two functions, <code>count()</code> and <code>increment()</code>.
      </p>
    </>,
  ),
  topic(
    'When does a check run?',
    <>
      <p>
        Lean checks the escrow's implementation and proofs at build time. The EVM checks inputs such
        as <code>msg.sender</code> and <code>block.timestamp</code> at runtime.
      </p>
      <dl className="terms">
        <dt>Missing function</dt>
        <dd>
          The escrow interface declares <code>settle()</code>. Lean rejects an implementation that
          omits it.
        </dd>
        <dt>Unauthorized settlement</dt>
        <dd>
          Before expiry, <code>require</code> reverts the call if the caller differs from the buyer.
          This check costs gas.
        </dd>
        <dt>Incorrect refund recipient</dt>
        <dd>
          Both the caller and the buyer have type <code>Address</code>. Refunding the caller
          type-checks, but breaks the{' '}
          <Link to="/docs/solidity/#prove-who-gets-paid">settlement proof</Link> when a third party
          requests the refund.
        </dd>
      </dl>
      <p>
        To bound the execution gas of the compiled function,{' '}
        <Link to="/docs/gas-budgets/">set a gas budget</Link>.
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
          Expand <strong>Published build</strong> to inspect the ABI, creation code, runtime
          bytecode, and Keccak-256 hashes.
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
      <Terminal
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

const First = [
  topic(
    'Read the interface',
    <>
      <p>
        Each field in <code>API</code> declares an external function. In Solidity terms,{' '}
        <code>count : View U256</code> declares a <code>view</code> function that returns a{' '}
        <code>uint256</code>. The declaration <code>increment : Call Unit</code> defines a
        nonpayable function with no return data.
      </p>
      <Example name="Counter" />
      <p>
        <code>deriving Interface</code> generates function signatures, a typed client, and the
        implementation type <code>API.Impl</code>. Click <strong>Edit</strong> and remove the line
        that defines <code>increment</code> in <code>impl</code>. Click <strong>Check</strong>. Lean
        points out the missing method. Use <strong>Rewind</strong> to restore the file.
      </p>
    </>,
  ),
  topic(
    'Follow the storage write',
    <>
      <p>
        <code>State.value</code> occupies one storage slot. <code>deriving Storage</code> computes
        the layout and generates a typed reference, <code>State.store.value</code>. An unwritten
        slot reads as zero.
      </p>
      <p>
        <code>impl</code> supplies both function bodies. The getter reads the slot with{' '}
        <code>.load</code>. In <code>increment()</code>, <code>+= 1</code> reads the same slot, adds
        one, and stores the result. An overflow reverts with <code>Panic(0x11)</code>.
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
      <Terminal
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
      <Example name="Delegation" from="structure IDelegation" to="structure Registry" />
    </>,
  ),
];

export const startPages = { '': Intro, 'first-contract': First };
