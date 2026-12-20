import { Link } from 'react-router';
import { Code, Terminal } from '../code';
import { filePath, sourcePath } from '../catalog';
import { Listing, topic } from './topic';
import { pipeline } from './pipeline';
import data from '../generated/counter.json';
import steps from '../generated/deployment.json';

import { CounterHistory, HistoryWindows } from '../lessons';
import { ExecutionTrace } from '../instruments';
import trace from '../generated/trace.json';
const { artifact, fixtures } = data;
const number = (n: number) => n.toLocaleString('en-US');
const storageCost = (tx: typeof trace.first) => tx.steps.find((step) => step.op === 'SSTORE')!.gas;
export const Compiler = [
  topic(
    'Which contracts does the proof cover?',
    <>
      <p>
        The compiler theorems apply to every contract <code>C</code> for which{' '}
        <code>compile C share backend = .ok out</code>. Under the{' '}
        <a href="#what-the-caller-supplies">stated assumptions</a>, a successful call to the runtime
        bytecode returns the same bytes and makes the same state changes as the Lean source. The
        theorems also cover deployment, reverts, and resource limits.
      </p>
      <p>
        Write <Link to="/docs/proofs/">handler laws</Link> for properties specific to your contract,
        such as which callers can change a limit. The compiler proof applies to each contract
        without additional proofs about its bytecode.
      </p>
    </>,
  ),
  topic(
    'Lower the contract',
    <>
      <p>
        The compiler takes a <code>Contract</code> with an interface, storage layout, and function
        implementations. At the source level, <code>C.call</code> reads the selector from raw
        calldata, checks the ABI arguments, and runs the corresponding handler. It also specifies
        how to reject malformed calldata.
      </p>
      <p>
        Lowering translates the dispatcher, ABI checks, and function bodies into an intermediate
        representation (IR) over 256-bit words. The lowering proof relates each typed field to its
        slot and bit range. In <Link to="/docs/first-contract/">Counter</Link>, the load in{' '}
        <code>count()</code> and the write in <code>increment()</code> use the same slot.
      </p>
      <div className="pipeline">
        {pipeline.map(({ name, file }, i) => (
          <Link key={file} to={filePath(file)}>
            0{i + 1} / {name}
          </Link>
        ))}
      </div>
      <p>
        Select a stage to inspect Counter's compiler output. The published examples and the
        browser's <strong>Build</strong> command use the same compiler. Both optimize the IR and
        assembly for creation and runtime code. <strong>Check</strong> runs Lean without requesting
        a bytecode build.
      </p>
    </>,
  ),
  topic(
    'Optimize word operations',
    <>
      <p>
        Constant folding and value numbering simplify expressions and reuse earlier results. The
        compiler tracks memory reads and writes and removes computations whose results the program
        never uses. With sharing enabled, the compiler can extract repeated code into procedures and
        optimize again. The final pass combines branches that share a failure path. For{' '}
        <code>increment()</code>, the{' '}
        <Link to={filePath('Counter.optimized.txt')}>optimized IR</Link> rejects a selector mismatch
        or a nonzero <code>msg.value</code> with one branch.
      </p>
      <Listing name="Passes" from="def improve" to="end Omegyu.Ir.Code" />
      <p>
        Consider a loop that sums an array. The{' '}
        <Link to={sourcePath('Omegyu.Ir.Law.Number', 483)}>index proof</Link> shows that the loop
        index stays below the array length on every iteration. If the loop leaves memory unchanged,
        the <Link to={sourcePath('Omegyu.Ir.Law.Memory', 484)}>memory proof</Link> lets the compiler
        reuse the array length. Together, these facts let the compiler remove a second bounds check
        on each read. It must discard cached values for storage slots that a call could change.
      </p>
      <p>
        The <Link to={sourcePath('Omegyu.Ir.Law.Pass')}>IR proofs</Link> establish the same
        execution result with or without code sharing. The{' '}
        <Link to="/docs/resources/">resource checker</Link> calculates bounds for the resulting
        bytecode separately.
      </p>
    </>,
  ),
  topic(
    'Check emission and assembly',
    <>
      <p>
        The compiler assigns values to the stack or memory and checks the assembly against the
        optimized IR. Compilation stops if this check fails. For example, the assembly for{' '}
        <code>increment()</code> keeps the previous value on the stack. After <code>ADD</code>,{' '}
        <code>LT</code> checks whether the sum wrapped below that value. An overflow reverts with{' '}
        <code>Panic(0x11)</code> before <code>SSTORE</code>.
      </p>
      <p>
        Before assembly optimization, Counter's runtime has {trace.labelsAndInstructions}{' '}
        instructions and labels in total. Its certified heap starts at byte {trace.heapBase}.
      </p>
      <Listing name="Compiler" from="def compile (" to="end Omegyu.Compile" />
    </>,
  ),
  topic(
    'Optimize assembly',
    <>
      <p>
        Compare the <Link to={filePath('Counter.assembly.txt')}>original assembly</Link> with the{' '}
        <Link to={filePath('Counter.assembly.optimized.txt')}>optimized assembly</Link>. Find the
        <code>count()</code> by its <code>SLOAD</code>, <code>MSTORE</code>, and <code>RETURN</code>{' '}
        instructions. The optimizer moves the getter after both revert paths. The{' '}
        <Link to={filePath('Trace.json')}>getter trace</Link> shows the new <code>RETURN</code>{' '}
        offset, {trace.read.steps.at(-1)!.pc}, up from {trace.emittedReturn}. Both listings encode
        to {trace.emittedBytes} bytes.
      </p>
      <p>
        <Link to={sourcePath('Omegyu.Compile.Assembly.Rule')}>Peephole rules</Link> recognize short
        instruction sequences. For example, two consecutive <code>SWAP1</code> instructions cancel
        each other. The optimizer can remove both.
      </p>
      <p>
        The <Link to={sourcePath('Omegyu.Compile.Assembly.Schedule')}>stack scheduler</Link> can
        consume a value on its last use or reuse a product already on the stack. It keeps the order
        of effects. If the assembly checker can't establish that the optimized code is equivalent,
        the compiler uses the original instructions. A separate{' '}
        <Link to={sourcePath('Omegyu.Compile.Assembly.Law.Sound', 161)}>size proof</Link> shows that
        the optimized assembly takes no more bytes to encode than the original, including jump
        destinations.
      </p>
    </>,
  ),
  topic(
    'Encode the instructions',
    <>
      <p>
        The assembler resolves labels to byte offsets and encodes the instructions. It rejects
        bytecode that fails to decode to the optimized instructions on the target fork. Under the
        theorem's assumptions, the original assembly and the emitted bytecode produce the same
        results when execution terminates. The proof allows a suffix such as ABI-encoded constructor
        arguments.
      </p>
      <Listing name="Assembly" from="theorem assembled_iff" to=" := by" />
    </>,
  ),
  topic(
    'From creation to a call',
    <>
      <p>
        <code>deploy_call_sound</code> first covers execution of the creation bytes with appended
        constructor arguments. If creation returns runtime bytecode, the source constructor
        succeeded. The proof connects the returned code and on-chain state to the constructor
        result, including the immutable values that later calls read.
      </p>
      <Listing name="Installed" from="theorem deploy_call_sound" to=" := by" />
      <p>
        <code>Installed.calls</code> uses the installed code for later invocations under its state
        and call hypotheses. <code>call_sound</code> relates execution of runtime bytes to the
        source call on the same raw input, including failures and rollback.
      </p>
      <p>
        On a matching return, the bytes equal the source output and the resulting world represents
        the new source state. On a matching revert, the bytes equal the source failure data and the
        frame rolls back.
      </p>
      <Listing name="Sound" from="theorem call_sound" to=" := by" />
    </>,
  ),
  topic(
    'Can compilation introduce a revert?',
    <>
      <p>
        <strong>Every revert restores the starting world.</strong> The revert data must match a
        failure of the source program unless the compiler proves that this invocation exceeded a
        capacity limit. In that case the only additional revert is <code>Panic(0x41)</code>.
      </p>
      <p>
        If the source handler succeeds but the bytecode panics, the proof identifies the allocation
        that exceeded the limit for that input, initial state, and heap base. For example,
        allocating 32 bytes starting at 2<sup>64</sup> - 33 fits. Starting one byte later puts the
        next free address at 2<sup>64</sup>, beyond the 64-bit limit.
      </p>
      <Listing name="Semantics" from="def Demand.Exceeds" to="/-- How a call ends." />
      <p>
        The last case in <code>Demand.Exceeds</code> covers an array whose elements occupy zero
        bytes. Appending an element still has to leave room for the count in a 256-bit word. The
        proof tracks the actual allocation request through optimization. If the contract itself
        calls <code>panicWith 0x41</code>, the compiler must preserve that source failure too. Both
        produce identical bytes on chain.
      </p>
      <Listing name="Capacity" from="def Reached" to="/-- A request reached in the executable" />
    </>,
  ),
  topic(
    'When resources suffice',
    <>
      <p>
        If execution has enough steps, memory, stack space, and allocation capacity,{' '}
        <code>Ended.of_fits</code> gives the source result and state guarantee for a non-static call
        or deployment. This is a partial correctness theorem. You need separate evidence for
        termination and gas use. A static call can also refuse a forbidden effect. See{' '}
        <Link to="/docs/resources/">Gas, memory, and stack</Link> for resource certificates.
      </p>
      <Listing name="Sound" from="def Ended" to="/-- A revert must match" />
      <Listing name="Sound" from="theorem Ended.of_fits" to=" := by" />
    </>,
  ),
  topic(
    'What the caller supplies',
    <>
      <ul>
        <li>
          Supply consistent code, message data, and block context. Relate the initial EVM world to
          the source state and respect the size bounds on calldata or creation code.
        </li>
        <li>
          Assume that the hash-derived storage locations in use are distinct. Model each external
          effect the program reaches, including child calls.
        </li>
        <li>
          Assume that the chain follows the modeled EVM and transaction lifecycle. The{' '}
          <Link to="/docs/lifetime/">transaction theorem</Link> adds metering, settlement, and a
          sequence of later calls.
        </li>
      </ul>
      <aside>
        Compare the bytes your deployment tool sends with the compiler output. Review the
        permissions, arithmetic, and external assumptions of each application.
      </aside>
    </>,
  ),
];

export const Lifetime = [
  topic(
    'Fund creation',
    <>
      <p>
        The <Link to="/docs/compiler/">single-frame theorem</Link> allows resource exhaustion.{' '}
        <code>Checked.deploy_calls_sound</code> adds the conditions that let you reason about a
        deployment and later transactions, including their gas costs. It applies to any certified
        contract, constructor arguments, and calls that meet those conditions.
      </p>
      <p>
        Start with <code>Contract.certify</code>. The resulting build binds a resource plan to the
        compiled bytes. On success it also supplies <code>build.Creation</code> evidence for
        constructor cost and capacity. The gas available for deployment must cover execution and
        code deposit. The transaction must carry the compiled creation bytes followed by the
        supplied argument bytes.
      </p>
      <Listing name="History" from="theorem Checked.deploy_calls_sound" to=" := by" />
    </>,
  ),
  topic(
    'Identify the installed account',
    <>
      <ol>
        <li>
          <strong>Refusal.</strong> Creation can fail before the constructor starts. This consumes
          the execution grant.
        </li>
        <li>
          <strong>Revert.</strong> Constructor execution can reject the input, including malformed
          arguments. The revert bytes agree with the source failure.
        </li>
        <li>
          <strong>Installation.</strong> A successful constructor determines the persistent store
          and immutable values. The deployment proof relates the installed runtime and its suffix to
          that result.
        </li>
      </ol>
      <p>
        Storage starts at zero on the new account. Each later transaction begins with fresh
        transient storage and logs. The proof carries the installation and persistent storage
        relation across settlement, including fee credits.
      </p>
    </>,
  ),
  topic(
    'Follow a sequence of calls',
    <>
      <p>
        Consider a sequence of transactions sent directly to the deployed contract. Each starts from
        the state left by the previous transaction. A successful call updates storage as the source
        program specifies. A revert leaves storage unchanged. Both outcomes incur gas charges.
      </p>
      <p>
        Try the second call. The counter rejects the unknown selector <code>0xffffffff</code>.
        Compare the count and the gas bill before and after that call. Lean generated these receipts
        by running the deployed bytecode in the Prague EVM.
      </p>
      <CounterHistory />
      <p>
        <code>Admissible</code> lists the assumptions. Each transaction must pass admission checks
        and have enough gas. The model must cover the external effects that occur, including child
        calls and their gas allowances when required. <code>Agrees</code> states the guarantee. The
        conclusion gives the source settlement, the{' '}
        <Link to="/docs/resources/">certified limits</Link> for the route, a bound on billed gas,
        and the next checkpoint.
      </p>
      <Listing name="History" from="structure Admissible" to="private theorem advance" />
      <p>
        <code>Lifetime.at_call</code> selects any call whose predecessors retained the account.
        Deleting the account ends its history. A new installation starts a new history.
      </p>
      <Listing name="History" from="theorem at_call" to=" := by" />
      <aside>
        The theorem assumes separation of the hash locations in use and a destination outside the
        precompiles. It covers consecutive transactions under the stated environment assumptions. To
        insert arbitrary third-party transactions, you would need to show how they preserve or
        change the relation.
      </aside>
    </>,
  ),
  topic(
    'Prove a rule for the final state',
    <>
      <p>
        Prove the storage invariant after deployment and show that every successful source call
        preserves it. If the account survives every transaction, <code>Throughout.finish</code>{' '}
        establishes the invariant for the final state and relates it to the deployed account.
        Reverts restore the previous storage values.
      </p>
      <p>
        The theorem also bounds the total billed gas by the sum of the per-call limits, including
        reverts. Each limit includes intrinsic gas and accounts for the transaction gas floor. For a{' '}
        <code>plusCalls</code> budget, it still depends on the gas charged to child calls.
      </p>
      <Listing name="History" from="theorem Throughout.finish" to=" := by" />
    </>,
  ),
  topic(
    'Prove an invariant across transactions',
    <>
      <p>
        Wrapped must hold enough ether to pay all holders together. Checking each balance alone
        would miss a shortfall. Two holders might each have a claim for 3 ETH when the contract
        holds only 5 ETH. The{' '}
        <Link to={sourcePath('Examples.Assets.Wrapped.Laws', 192)}>solvency condition</Link> adds
        the claims of any group of distinct holders using natural numbers.
      </p>
      <p>
        Write the condition once, then prove an{' '}
        <Link to={sourcePath('Omegyu.Logic.Invariant', 167)}>Invariant</Link> for the assembled
        contract. Show that deployment establishes it and that extra ether alone preserves it. Use{' '}
        <code>invariant_entries</code> to check the dispatch table. Lean handles views and asks for
        a proof for each remaining method and the receiver.
      </p>
      <p>
        In <Link to={sourcePath('Examples.Assets.Wrapped.Laws', 248)}>Wrapped's proof</Link>, a
        deposit increases the caller's credit by the ether already received. A withdrawal debits the
        caller before making the payment. While the lock is held, callbacks must preserve storage
        and leave at least the remaining ether in the contract. The lock proves the storage
        condition in a world of DSL contracts.
      </p>
      <p>
        <Link to={sourcePath('Omegyu.Compile.Law.Sound.Invariant', 176)}>
          Checked.deploy_invariant
        </Link>{' '}
        gives you a proof for every admissible sequence of calls and outside activity while the
        installation survives. Calls require a distinct sender and enough room for the incoming
        value. A revert rolls back the transfer before the EVM settles fees.
      </p>
      <p>
        By default, other transactions can add ether if they leave the code and storage intact. Fee
        credits that fit in the balance word also meet this policy. If your proof requires an
        unchanged balance, use <code>adjust := Eq</code>. You must then show that both fee
        settlement and outside activity leave the balance unchanged.
      </p>
      <h3 id="prove-that-recorded-assets-are-backed">Prove that recorded assets are backed</h3>
      <p>
        A vault holds 175 tokens. Someone transfers 7 tokens directly to its address. The vault now
        holds 182 tokens but still records 175 as assets. Prove that the token balance covers
        recorded assets and that share balances add up to the outstanding supply.
      </p>
      <p>
        Use the same <Link to="/docs/linked-contracts/">registration</Link> for gas and payments.
        The{' '}
        <Link to={sourcePath('Omegyu.Std.ERC.Vault.Law.Protocol', 180)}>
          vault deployment proof
        </Link>{' '}
        checks which token the constructor selects. Token proves that transfers move the requested
        amount. Vault proves that it never grants an allowance on its reserve. This matters because
        a spender could otherwise withdraw tokens directly through <code>transferFrom</code>.
      </p>
      <p>
        <Link to={sourcePath('Omegyu.Std.ERC.Vault.Law.Protocol', 223)}>Pricing.history</Link>{' '}
        covers any admitted sequence of transactions to either address while both contracts stay
        installed. The addresses must differ and the vault can't be the transaction sender. A revert
        restores both ledgers and still costs gas. Use the{' '}
        <Link to={sourcePath('Omegyu.Compile.Law.Sound.Protocol', 287)}>network theorem</Link> for
        your own property over persistent storage.
      </p>
      <h3>Combine contracts or track history</h3>
      <p>
        To reason about several accounts, start with the{' '}
        <Link to={sourcePath('Omegyu.Compile.Law.Sound.Transitions', 100)}>installed contract</Link>{' '}
        and choose what to observe in the settled EVM world. Use{' '}
        <Link to={sourcePath('Omegyu.Logic.TransitionSystem', 83)}>sync</Link> to combine two
        proofs. Both contracts must agree on the same change to the world. For example, a deposit
        into one reserve must also satisfy the other reserve's rules for outside activity.
      </p>
      <p>
        If a proof needs a running total, use{' '}
        <Link to={sourcePath('Omegyu.Logic.TransitionSystem', 99)}>track</Link>. Lean proves that
        every execution has exactly the total computed from its events. The contract needs no extra
        storage. Use <code>record</code> to include observations from before and after each step,
        such as the amount actually paid on a partial withdrawal.
      </p>
    </>,
  ),
];

export const Execution = [
  topic(
    'Step through the counter',
    <>
      <p>
        When the site builds, the Lean Prague interpreter deploys the counter and runs the{' '}
        <Link to="/docs/lifetime/#follow-a-sequence-of-calls">four transactions</Link>. It checks
        the runtime, resource limits, and count after each transaction. Step through creation and
        the three successful calls below. The bars show stack height before each instruction, with a
        baseline for the empty stack.
      </p>
      <ExecutionTrace />
      <p>
        Both increments first read a cold slot. The read warms the slot for the write within that
        transaction. Find <code>SSTORE</code>, then switch between increments. The instruction costs{' '}
        {number(storageCost(trace.first))} gas for the first write and{' '}
        {number(storageCost(trace.again))} for the next. The difference comes from the original and
        new values.
      </p>
      <p>
        Click the link below the trace to open the selected instruction in <code>Trace.json</code>.
        The running total includes instructions through that step. Code deposit happens after the
        constructor returns. The transaction total also includes intrinsic gas. Inspect the{' '}
        <Link to={filePath('Trace.lean')}>Lean driver</Link> or{' '}
        <Link to={filePath('Trace.json')}>trace data</Link>.
      </p>
    </>,
  ),
  topic(
    'Relate receipts to the rules',
    <>
      <p>
        Omegyu implements the EVM in Lean. The <code>transaction</code> theorem verifies execution
        and gas accounting against Omegyu's model of Prague, the execution layer of Pectra. It
        applies whenever the interpreter returns a receipt, including a revert or an exceptional
        halt.
      </p>
      <p>
        The proof covers a creation collision before execution or the full sequence of local
        instructions. For a nested call, it covers the child frame and the caller's continuation. If
        an external model supplies a reply, the proof takes that reply as an input.
      </p>
      <Listing name="Execution" from="theorem transaction" to=" := by" />
      <p>
        Applying the theorem to a live chain assumes the client implements the same rules.{' '}
        <a href="#check-against-ethereum-fixtures">Ethereum's execution tests</a> provide an
        independent check for the inputs they cover.
      </p>
    </>,
  ),
  topic(
    'Run the interpreter locally',
    <>
      <p>
        Use the native Nix template to execute a transaction without a client node. From an empty
        directory, initialize the project and run the example. The commands use the planned first
        release.
      </p>
      <Terminal text={steps.native} />
      <p>
        The example sends the BN254 generator and the point at infinity to the addition precompile.
        The interpreter must return the generator. The receipt reports the gas charged, including
        intrinsic gas. Prague charges at least the calldata floor.
      </p>
      <Code readOnly language="lean" name="Main.lean" text={steps.replay} />
      <p>
        For an existing project, follow the{' '}
        <a href="https://github.com/cryptware-io/omegyu/tree/master/lean/native#use-your-own-flake">
          Nix setup guide
        </a>
        . Lake links gnark-crypto when you import <code>OmegyuNative</code>. This example needs
        native Lean. You can write and verify contracts in the browser.
      </p>
    </>,
  ),
  topic(
    'Check against Ethereum fixtures',
    <>
      <p>
        The repository includes all {number(fixtures.total)} cases tagged Prague in{' '}
        <a
          href={
            'https://github.com/ethereum/execution-specs/releases/tag/tests%40' + fixtures.release
          }
        >
          Ethereum's official execution tests {fixtures.release}
        </a>
        . The table counts cases by format. Several formats exercise the same transactions. Tests
        for transitions between forks have separate labels.
      </p>
      <dl className="counts">
        {Object.entries(fixtures.cases).map(([format, count]) => (
          <div key={format}>
            <dt>
              <code>{format}</code>
            </dt>
            <dd>{number(count)}</dd>
          </div>
        ))}
      </dl>
      <p>
        The Prague workflow runs all {number(fixtures.total)} cases on each push to{' '}
        <code>master</code>. To repeat the run, initialize the curve library and run the same checks
        from the repository root.
      </p>
      <Terminal
        text={
          'git submodule update --init lean/native/gnark-crypto\nnix develop .#ci -c ci/prague.sh'
        }
      />
      <p>
        Passing the tests shows that the interpreter matched the expected results for those inputs.
        Other inputs still rely on the assumption that Omegyu's rules match Ethereum's.
      </p>
      <p>
        State tests check receipts, gas, logs, and state roots. Admission tests cover rejected
        envelopes. Block fixtures supply transaction context, including the recent parent hashes
        used by <code>BLOCKHASH</code>. For standalone state tests, the fixture generator supplies a
        synthetic history. Consensus and peer synchronization are outside this check.
      </p>
      <p>To replay one state test, filter by format and part of its name.</p>
      <Terminal
        text={'nix develop .#ci -c just prague state_test test_tstore_rollback_on_failed_create'}
      />
      <p>
        The offline runner executes all 17 Prague precompiles without a client node. Lean handles
        their input rules and charges. An adapter to gnark-crypto supplies curve membership,
        addition, multiplication, pairing, field mapping, and recovery. Those primitives and the
        native host are trusted. SHA-256, Keccak, and RIPEMD-160 run in Lean.
      </p>
    </>,
  ),
  topic(
    'Read historical block hashes',
    <>
      <p>
        At height 1,000, block 999 is the parent. The <code>BLOCKHASH</code> opcode returns the hash
        of any block from 744 through 999. Older, current, and future heights return zero. To reach
        further back, <a href="https://eips.ethereum.org/EIPS/eip-2935">EIP-2935</a> provides a
        system contract with 8,191 slots. <code>History.read</code> calls that contract with the
        requested height as a single 32-byte word.
      </p>
      <p>
        Choose how many blocks to look back. The{' '}
        <a href="/sources/HistoryReceipts.lean">Lean driver</a> deploys the two methods below at
        block 10,000, supplies distinct test hashes for previous blocks, and checks both results at
        each depth. At 257 blocks back, only the system contract returns the hash.
      </p>
      <HistoryWindows />
      <Listing name="BlockHashes" from="structure API" to="theorem routes" />
      <p>
        Supply previous hashes in order, starting with the parent. Both methods use the same
        history. These proofs show that the installed methods return the supplied hashes for blocks
        999 and 998 and leave state unchanged. The second assumes an ordinary caller, the system
        contract, and enough gas. The supplied hashes are inputs to the proof.
      </p>
      <Listing name="BlockHashes" from="variable (c" to="end BlockHashes" />
      <p>
        The <Link to={sourcePath('Omegyu.Std.History.Law')}>general laws</Link> cover symbolic
        heights and histories. Use <code>History.blockHash_ancestor</code> for a known hash within
        the last 256 blocks. Use <code>History.blockHash_zero</code> for a height outside that
        window or a hash you left out of a partial history. For example, if you supply just the
        parent, the model returns zero for the grandparent.
      </p>
      <p>
        Set <code>activation</code> to the first block that records its parent in the system
        contract. Earlier slots start at zero. The opcode can still return earlier hashes within its
        own window. An out-of-range contract request reverts. The helper also reverts if a
        successful response has the wrong size.
      </p>
      <p>
        For a fresh EVM snapshot, pass the same block to
        <Link to={sourcePath('Omegyu.Evm.Prague.History')}> Prague.History.world</Link>. When
        processing consecutive blocks, keep the resulting world and run <code>recordParent</code>{' '}
        once before each block's transactions. The block runner already does this. It runs the
        deployed bytecode with a separate gas grant. Individual transactions read the resulting
        storage.
      </p>
      <p>
        From <code>lean/</code>, replay the 48 official cases in three formats. The second command
        tests a full rotation with 8,192 synthetic parent hashes and checks every retained hash
        against the running contract.
      </p>
      <Terminal
        name="Terminal / lean/"
        text={'lake exe fixtures run eip2935\nlake exe fixtures history'}
      />
    </>,
  ),
];

export const Artifacts = [
  topic(
    'Read the counter artifact',
    <>
      <p>
        This site builds the <Link to="/docs/first-contract/">counter</Link> and publishes its{' '}
        <Link to={filePath('Counter.json')}>JSON artifact</Link>. The creation code has{' '}
        {(artifact.bytecode.length - 2) / 2} bytes. The runtime has{' '}
        {(artifact.deployedBytecode.length - 2) / 2} bytes.
      </p>
      <div className="bytecode">
        <Code readOnly language="ir" name="deployedBytecode" text={artifact.deployedBytecode} />
      </div>
      <details>
        <summary>ABI</summary>
        <Code readOnly language="json" name="abi" text={JSON.stringify(artifact.abi, null, 2)} />
      </details>
      <details>
        <summary>Persistent storage</summary>
        <Code
          readOnly
          language="json"
          name="storageLayout"
          text={JSON.stringify(artifact.storageLayout, null, 2)}
        />
      </details>
      <p>
        Use <code>bytecode</code> for contract creation. For contracts with constructor inputs,
        append the ABI-encoded arguments. Immutable values can add a suffix to the runtime returned
        by creation. The counter has no such suffix.
      </p>
    </>,
  ),
  topic(
    'Try a local deployment',
    <>
      <p>
        Open <Link to={filePath('Counter.json')}>Counter.json</Link> and click{' '}
        <strong>Download</strong>. In a separate terminal, run <code>anvil --hardfork prague</code>.
        In the directory where you saved the file, run the following commands with Foundry,{' '}
        <code>jq</code>, and a disposable unlocked local account.
      </p>
      <Terminal
        text={`rpc=http://127.0.0.1:8545
sender=$(timeout 15s cast rpc --rpc-url "$rpc" eth_accounts | timeout 5s jq -r '.[0]')
sendLocal() { timeout 30s cast send --rpc-url "$rpc" --unlocked --from "$sender" "$@"; }
address=$(sendLocal --json --create "$(timeout 5s jq -r .bytecode Counter.json)" | timeout 30s jq -r .contractAddress)
sendLocal "$address" 'increment()'
timeout 15s cast call --rpc-url "$rpc" "$address" 'count()(uint256)'`}
      />
      <p>
        The getter should return 1. Compare <code>cast code</code> for that address with the runtime
        above. This checks one deployment. The <Link to="/docs/compiler/">compiler theorems</Link>{' '}
        explain how the general result applies.
      </p>
    </>,
  ),
  topic(
    'Build the repository examples',
    <>
      <Terminal name="Terminal / lean/" text="lake exe artifacts out" />
      <p>
        Open a JSON file in <code>out/</code> to inspect the ABI, creation bytes, and runtime
        bytecode. The persistent and transient storage descriptions use the Solidity layout format.
        Omegyu also reports outbound calls and whether the contract sends ether.
      </p>
    </>,
  ),
];
