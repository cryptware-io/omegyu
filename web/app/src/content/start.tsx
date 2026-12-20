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
        In Lean, a <code>structure</code> is a record of named fields. Each field in{' '}
        <code>API</code> declares a public method. Its type follows the colon. For example,{' '}
        <code>count : View U256</code> declares a read-only method that returns a 256-bit unsigned
        integer. The <code>increment</code> method can write state. Its result type is{' '}
        <code>Unit</code>, so the ABI returns no data.
      </p>
      <Example name="Counter" />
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
