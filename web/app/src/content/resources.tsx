import { Link } from 'react-router';
import { sourcePath } from '../catalog';
import { Quote, Receipts } from '../instruments';
import { Listing, topic } from './topic';

export const Resources = [
  topic(
    'Read a certificate',
    <>
      <p>
        A resource certificate tells you how much execution gas, memory, and stack space the
        compiled bytecode can use under the stated assumptions. Each call frame has its own memory
        and operand stack. The checker measures memory and peak stack height in 32-byte words. Call
        depth has a separate limit.
      </p>
      <p>
        Open the <Link to="/playground/?example=Counter">counter</Link> and expand{' '}
        <strong>Published build</strong>, then <strong>Resource certificate</strong>. In Lean,{' '}
        <code>Contract.build</code> returns the bytecode, a proof that compilation produced it, and
        a certificate covering creation and the entire dispatch table. <code>Build.covers</code>{' '}
        shows that every input selects a row, even when the selector is missing or unknown.
      </p>
      <Receipts />
      <p>
        The table compares measurements from the <Link to="/docs/execution/">counter trace</Link>{' '}
        with certified maxima. Each increment runs in a separate Prague transaction. The first
        writes 1 to a zero slot. The second replaces 1 with 2. The two calls use different amounts
        of gas, but the same certified maximum covers both.
      </p>
      <p>
        To calculate the gas used on a Prague receipt, add intrinsic gas to gross execution gas,
        then subtract the capped refund. Compare the result with the calldata floor and use the
        larger value. The floor is 21,000 gas plus 10 per zero byte and 40 per nonzero byte. The
        deployment bound includes the cost of depositing the runtime code. A separate blob fee can
        apply.
      </p>
    </>,
  ),
  topic(
    'Choose the guarantee you need',
    <dl className="terms">
      <dt>All inputs</dt>
      <dd>
        A successful static estimate covers the route across starting states and access sets.{' '}
        <code>image.certify</code> checks the requested ceilings and allocation safety. It rejects
        any unresolved route.
      </dd>
      <dt>One set of arguments</dt>
      <dd>
        Use <code>image.method sig args</code> without choosing a maximum size. An{' '}
        <code>.inspected</code> result bounds execution across starting states. A{' '}
        <code>.metered</code> result uses the transaction grant as the spending limit. It leaves
        open how much gas the call needs to finish.
      </dd>
      <dt>A bounded input family</dt>
      <dd>
        With <code>certify_equations</code>, give each method a size range and a price function. To
        look up individual prices in Lean, use <code>image.toCompilation.certifyMethod</code>.
      </dd>
      <dt>One transaction</dt>
      <dd>
        Use <code>image.charges tx block world</code> to evaluate the compiled bytes. The result
        gives you the cost of the root frame, the charges outside it, and the refund credit.{' '}
        <code>terms.gas tx</code> computes the net price.{' '}
        <Link to={sourcePath('Omegyu.Compile.Resources.Equation', 190)}>Compile.gas_equation</Link>{' '}
        proves the price and forecast guarantees for every successful Prague compilation.
      </dd>
    </dl>,
  ),
  topic(
    'How the checker bounds a frame',
    <>
      <p>
        Start at the dispatcher with the calldata facts for one route. The analyzer follows each
        possible branch and tracks stack values, access history, and memory ranges. A bound must
        cover each reachable exit, including a revert. The most expensive path can differ from the
        path with the highest stack.
      </p>
      <dl className="terms">
        <dt>Stack</dt>
        <dd>
          Prague allows up to 1,024 words per frame. A certificate can establish a lower peak. For
          example, replacing the top word on a full stack keeps the height at 1,024. Pushing another
          word would overflow the stack.
        </dd>
        <dt>Memory</dt>
        <dd>
          Round the end of each nonempty byte range up to a word. Expansion charges the increase in
          the cumulative memory price. A read can expand memory, including the final read that
          returns bytes. See the{' '}
          <Link to={sourcePath('Omegyu.Evm.Gas.Memory.Law')}>memory laws</Link>.
        </dd>
        <dt>Storage</dt>
        <dd>
          Once a transaction accesses a storage slot, a later access to that slot can cost less. The
          analyzer follows duplicated keys through stack operations and drops access facts across
          external calls. The execution model accounts for the original, current, and new values.{' '}
          <Link to="/docs/execution/">Compare two writes</Link> to the same slot.
        </dd>
      </dl>
      <p>
        These limits describe one frame. A receipt can report a higher peak if a child call uses
        more memory or stack space. The counter makes no external calls, so the table compares the
        same frame on both sides.
      </p>
    </>,
  ),
  topic(
    'Declare a budget',
    <>
      <Listing name="Wrapped" from="def certified" to="end Examples.Wrapped" />
      <p>
        <code>certify_contract</code> checks the declaration and infers missing fields and routes.
        It covers deployment, every installed method, a receiver if present, short calldata, and
        unknown selectors. A recognized selector with malformed arguments belongs to that method.
      </p>
      <p>
        Use <code>certify_equations</code> to check only the listed methods. Each row starts with{' '}
        <code>.method</code> and the interface signature. Give it a fixed limit or a formula. A
        method certificate leaves deployment and allocation safety to separate checks.
      </p>
      <ul>
        <li>
          <code>.total n</code> covers the frame and all of its children.
        </li>
        <li>
          <code>.plusCalls n</code> gives a ceiling of <code>n + x</code>. The constant covers local
          work. The variable <code>x</code> counts the gas that child calls consume, including each
          descendant once.
        </li>
        <li>
          Use <code>{'{ gas := .total 3000, memory := 4, stack := 5 }'}</code> to set all three
          limits.
        </li>
      </ul>
      <p>
        If you specify a fixed budget, Lean checks the limits when it processes the declaration. For
        computed budgets, <code>Contract.certify</code> returns either a build with its proof or an
        error.
      </p>
      <p>
        For a standalone proof of the runtime limits on Wrapped's bytecode, write{' '}
        <code>def budgets : contract.Budgets := by certify_image certified</code>. The elaborator
        proposes the bytes. Lean's kernel checks the bounds for every route. The{' '}
        <Link to={sourcePath('Omegyu.Evm.Resource.Stack.Image', 119)}>
          instruction lookup proof
        </Link>{' '}
        shows that the checker reads the same instructions and jump destinations as the EVM. Use{' '}
        <code>budgets.compile</code> to check that a fresh build emits the same bytes.
      </p>
      <aside>
        An upper bound can exceed the block gas limit even when a particular call fits. To narrow
        the bound, constrain the inputs or the behavior of external calls.
      </aside>
    </>,
  ),
  topic(
    'Price external work',
    <>
      <p>
        The caller pays for account access, value transfer, memory, and any work after the reply. A
        gas cap limits how much gas the caller forwards. The receiver can still fail, and the
        checker needs a separate bound on the size of the reply.
      </p>
      <p>
        If you know the target bytecode, supply a{' '}
        <Link to={sourcePath('Omegyu.Compile.Resources.Children')}>child certificate</Link>. Match
        the installed image, call mode, and external call model. The gas you forward must cover the
        child execution. These requirements also apply to calls to the same contract. Prove
        separately that the parent resumes as specified.
      </p>
      <p>
        The Prague table covers ECRECOVER, SHA-256, RIPEMD-160, identity, modular exponentiation,
        BN254 addition, multiplication, and pairing, BLAKE2f, and KZG point evaluation. It also
        prices the seven BLS12-381 operations for addition, multiscalar multiplication, pairing, and
        mapping field elements to curve points. The table prices native work separately from the
        instructions that set up the call. Some invalid inputs consume the entire grant. An invalid
        ECRECOVER signature instead returns an empty result.
      </p>
      <p>
        The <Link to="/docs/groth16/">Groth16 verifier</Link> checks two public inputs. Its typed
        curve calls request the Prague price for each batch. Even if a point is invalid, the three
        calls can spend at most 210,628 gas on native operations. The execution ceiling includes
        those charges, the call instructions, and the rest of the verifier.
      </p>
      <Listing name="Verifier" from="def certified" to="end Examples.Verifier" />
    </>,
  ),
  topic(
    'Why reply size matters',
    <>
      <p>
        Open the{' '}
        <Link to="/playground/?example=Escrow" target="_blank" rel="noopener">
          Escrow playground
        </Link>{' '}
        in a new tab. Expand <strong>Published build</strong> and{' '}
        <strong>Resource certificate</strong>. The <code>fund</code> method calls a token. A
        successful transfer returns a Boolean in one word. If the token reverts, Escrow copies the
        entire revert message before passing it back. The copy counts toward Escrow's local gas
        cost. The token call counts separately.
      </p>
      <p>
        Let <var>r</var> be the largest reply in words, including revert data. Round up to the next
        whole word. The checker counts the gas used by child calls once, charges per word copied,
        and includes memory expansion up to the highest address the caller touches. The bound allows
        for the most expensive branch and the longest copy, even if they occur on different paths.
      </p>
      <p>
        Enter <code>32</code> bytes. Then try <code>4096</code>. Compare the memory and gas columns.
        Clear the input to recover the formula. A limit here changes the calculation. It adds no
        check to the deployed contract.
      </p>
      <p>
        <Link to={sourcePath('Omegyu.Compile.Resources.Build', 164)}>Build.boundedByReply</Link>{' '}
        proves the bound if the return buffer never exceeds <var>r</var> words during the call. Use{' '}
        <code>row.byReply</code> and <code>(curve.eval r).budget</code> in Lean. The JSON keeps the
        unconditional estimate, which can be too loose for an unrestricted target. Some paths also
        need a bound on inputs or another memory offset.
      </p>
    </>,
  ),
  topic(
    'Reuse a compiled callee',
    <>
      <p>
        If the target is another Omegyu contract, register its build at the address that supplies
        the code. Provide the immutable values from its constructor. Wrapped has no immutable data,
        so use <code>()</code>.
      </p>
      <Listing name="Linked" />
      <p>
        <code>Network.resolve</code> checks the actual runtime, immutable bytes, calldata, static
        mode, gas allowance, and input domain. It also checks that a native or oracle call did not
        intercept execution. A mismatch at a registered address fails the check. Unregistered
        destinations still require an external behavior assumption.
      </p>
      <p>
        Given these checks on reached calls, <code>Network.Ready.children</code> supplies the child
        resource evidence, including callbacks. <code>Ready.respond</code> connects the typed reply
        to the callee's source through the compilation theorem. You still need a matching initial
        state and environment, distinct hash-derived storage locations, and a model of the
        interactions that occur. A <Link to="/docs/solidity/">token payment</Link> needs a separate
        law about what the token does to balances. See how to{' '}
        <Link to="/docs/linked-contracts/">combine the certificates for a vault and token</Link>.
      </p>
    </>,
  ),
  topic(
    'Quote by input size',
    <>
      <p>
        <code>DoubleHash</code> calls SHA-256 twice. The first call hashes your message. The second
        always hashes the 32-byte digest. The table below checks messages from 0 through 1,024
        bytes. Click <strong>32</strong>, then <strong>33</strong>. The extra byte makes the first
        call read one more word.
      </p>
      <Quote />
      <p>
        Run <code>#gas_equation contract IDoubleHash.hash256.sig for 80</code> in the example
        namespace. Copy the row into <code>certify_equations</code>. Here the function has a name so
        the tests can reuse it. A cheaper build still passes.
      </p>
      <Listing name="DoubleHash" from="def hashCost" to="end Examples.DoubleHash" />
      <p>
        The contract example checks the same formula up to 80 bytes, the size of a Bitcoin block
        header. Replace <code>80</code> with <code>(.exact 80)</code> for one length or{' '}
        <code>(.between 32 64)</code> for an inclusive range.
      </p>
      <p>
        For <code>n</code> words rounded up from the byte length, memory reaches at most{' '}
        <code>15 + n</code> words. Prague charges <code>3m + floor(m^2 / 512)</code> for expansion
        from zero to <code>m</code> words. The two native hashes contribute at most{' '}
        <code>132 + 12n</code> gas within the total.
      </p>
      <Listing name="DoubleQuote" from="theorem message_bound" to=" := by" />
      <p>
        The theorem connects the canonical ABI encoding to the result of <code>quote</code> for
        every message in range. The size limit constrains this certificate. It adds no runtime
        guard. A quote alone does not establish that a call succeeds or that arbitrary calldata is
        canonical.
      </p>
    </>,
  ),
  topic(
    'Freeze an equation',
    <>
      <p>
        Run <code>#gas_equation contract IEscrow.fund.sig</code> in the Escrow namespace. Copy the
        result into <code>certify_equations</code>. Lean rejects a change to the reply coefficients,
        even if the new code costs less. A fixed ceiling permits cheaper code.
      </p>
      <Listing name="Escrow" from="def certified" to="end Examples.Escrow" />
      <p>
        For <code>r</code> reply words, the gas ceiling for <code>fund</code> is{' '}
        <code>29,053 + 3r + Memory.price(max(4, r))</code> plus child gas. Count the largest reply,
        including a revert. The stack ceiling is 12 words.
      </p>
      <p>
        With <code>.memory</code>, use the largest requested memory footprint or copy or hash width
        in words. Include requests that run out of gas. The equation bounds spending for any word
        limit that covers those requests. It leaves that limit as an input.
      </p>
      <p>
        Prefer <code>.total</code> when you can bound all child calls. For example, reading a
        managed limit has a fixed ceiling. A scheduled change forwards the entire calldata to the
        external manager. The manager can also revert with variable-length data.
      </p>
      <Listing name="ManagedLimit" from="def limits" to="end Examples.ManagedLimit" />
      <p>
        The standalone contract and the implementation for proxies share the same limits. Lean
        checks each program separately. The 2,300 gas limit for the getter covers the
        implementation. A call through the{' '}
        <Link to={sourcePath('Omegyu.Std.ERC.ERC1967Proxy')}>ERC-1967 proxy</Link> also pays for the
        slot read, delegation and data copies in the forwarding frame.
      </p>
    </>,
  ),
  topic(
    'Price a Merkle claim',
    <>
      <p>
        Run <code>#gas_equation contract IAirdrop.claim.sig for 32</code> to get the price function.
        Lean reads the proof length from the ABI. The number after the signature specifies the
        largest proof in this certificate. It adds no runtime limit.
      </p>
      <Listing name="Airdrop" from="def certified" to="end Examples.Airdrop" />
      <p>
        The <Link to={sourcePath('Tests.Airdrop', 21)}>claim bound</Link> covers every recipient,
        amount, root and starting bitmap. It also covers invalid proofs. For <code>n</code> siblings
        and replies of at most <code>r</code> words, allow <code>30,415 + 788n + 3r</code> gas for
        local work, then add memory expansion to <code>max(12 + 8n, r)</code> words and the token's
        gas. The caller uses at most 31 stack words.
      </p>
      <p>
        When the cost depends on stored data, use <code>.cases</code> to specify the deployments and
        calls to check. The Quorum example checks first approvals in flat councils with 1 through 12
        signers. This result applies only to the generated cases. A nested council with the same
        number of signers can cost more.
      </p>
      <Listing name="Quorum" from="def approvalCase" to="end Examples.Quorum" />
    </>,
  ),
  topic(
    'Bound several arguments',
    <>
      <Listing name="Many" />
      <p>
        Run <code>#gas_equation contract IRequest.process.sig for (.args [64, 64, 2])</code> to
        generate the row. The <Link to={sourcePath('Tests.Gas.Loops', 180)}>example</Link> adds the
        two rounded word counts before calculating the price.
      </p>
      <p>
        <code>.args [64, 64, 2]</code> supplies one inclusive maximum per argument. The first two
        bounds count bytes in separate strings. The third bounds the value of the unsigned count.
        Each byte string rounds up independently. Each string needs zero, one, or two words. With
        three possible counts, this gives 27 regions.
      </p>
      <p>
        Use <code>.skip</code> for an unconstrained argument when the other sizes can still be
        located. Use <code>.fields</code> for nested fields and <code>.each</code> for a repeated
        bound. <code>.each</code> passes the element count and the sum of each size measure to the
        formula. The ABI checker also checks each element.
      </p>
      <p>
        Use <code>.args [.exact 33, .between 2 35, .exact 2]</code> to fix the message length and
        loop count. The proof length can still vary. Lean infers a ceiling of{' '}
        <code>775 + 3 * proofWords + Memory.price (7 + proofWords)</code> gas. Only the two word
        ranges that intersect the requested lengths need checking.
      </p>
      <p>
        For inferred formulas, the verifier uses monotonicity to cover every input in a region. A
        user-supplied function may distinguish sizes in the same region. The verifier checks those
        points individually. The <code>regions</code>, <code>points</code>, and <code>fuel</code>{' '}
        options control analysis work. They do not change the deployed code.
      </p>
      <p>
        A method certificate applies only to its domain and installed bytes. The{' '}
        <Link to="/docs/lifetime/">lifetime theorem</Link> uses a complete plan and additional
        evidence about capacity, the environment, and funding.
      </p>
    </>,
  ),
];
