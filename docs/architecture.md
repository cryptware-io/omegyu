# How a Lean contract becomes EVM bytecode

An author defines an interface, state, handlers and a deployment. The
compiler takes an [assembled contract](../lean/Omegyu/Lang/Contract.lean).
The source model executes the installed handlers. The byte machine executes
the emitted bytes. The soundness results relate the two executions.

## Follow the pipeline

| Step | Result | Evidence |
| --- | --- | --- |
| [Elaborate](../lean/Omegyu/Dsl/README.md) | Typed statements, signatures and storage references | [Source semantics](../lean/Omegyu/Lang/Semantics.lean) and [uniformity](../lean/Omegyu/Lang/Related.lean) |
| [Install](../lean/Omegyu/Lang/Inventory.lean) | Constructor, dispatch table, receiver, reservations and ABI | [Route inventory](../lean/Omegyu/Compile/Law/Inventory.lean) and [handler lookup](../lean/Omegyu/Logic/Handler.lean) |
| [Lower](../lean/Omegyu/Compile/Lower.lean) | Word operations, memory access, ABI checks and control flow | [Lowering agreement](../lean/Omegyu/Compile/Law/Sound/Lowered.lean) |
| [Optimize](../lean/Omegyu/Ir/Pass.lean) | Transformed intermediate code | [Pass laws](../lean/Omegyu/Ir/Law/Pass.lean) |
| [Emit and assemble](../lean/Omegyu/Compile/Contract.lean) | Creation code and a runtime template | [Checked emission](../lean/Omegyu/Compile/Law/Sound/Emitted.lean) and [decoding](../lean/Omegyu/Evm/Asm/Decode.lean) |
| [Execute](../lean/Omegyu/Evm/Machine.lean) | Return data, effects or a classified failure | [Compiler soundness](../lean/Omegyu/Compile/Law/Sound.lean) and [Prague transactions](../lean/Omegyu/Evm/Prague/Execution.lean) |

## Tie code to the contract that installs it

A constructor returns the value that deployment embeds in the runtime.
Statements, methods, modules, receivers and policies carry the type of that
value as an index: `Stmt V ι τ`, `Method ι` and `Module ι`. A read of the
value is the statement `Stmt.immutable : Stmt V ι ι.ty`, so it has the
installed type by construction. A [contract](../lean/Omegyu/Lang/Contract.lean)
holds `methods : List (Method immutables)` beside a constructor that returns
`immutables`. Code that reads one type can't be installed behind a
constructor that returns another.

[Parts](../lean/Omegyu/Dsl/Parts.lean) compose modules that each install a
value. `a ++ b` takes the constructor arguments of both, stores both values
once and gives each module its own. The
[composition laws](../lean/Omegyu/Logic/Parts.lean) state that each method
answers as it did alone and that the constructors run in order.

## Choose what proxies share

An ERC-1967 proxy runs the implementation's code with the proxy's storage.
A constructor result embedded in the implementation's bytecode is shared by
every proxy that points to it. Changing implementations can change that
value. The proxy's forwarding code contains no copy of it.

For values that vary per proxy, apply [`part.kept "namespace"`](../lean/Omegyu/Std/Security/Initializable.lean)
before `.proxied`. This converts the constructor result to a storage field.
The initializer writes it in the proxy's account, and getters read it from
that account. The [ownership check](../lean/Omegyu/Std/Security/Initializable/KeptLaw.lean)
allows only one direct write to that root across all parts of the initializer.
An upgrade still needs to preserve the storage layout and access rules.

[Tests.Parts](../lean/Tests/Parts.lean) deploys two proxies that share the
same escrow terms in the implementation's code and set different fees in
their own storage.

## Read the main theorems

[Compile.deploy_sound and Compile.call_sound](../lean/Omegyu/Compile/Law/Sound.lean)
quantify over successfully compiled contracts. The runtime theorem compares
a call with `Contract.call`. The creation theorem compares the constructor
with `Contract.deploy`. A normal return agrees on the bytes and represented
world. The [installation theorem](../lean/Omegyu/Compile/Law/Sound/Installed.lean)
connects the constructor result to later reads of the immutable suffix.

A revert restores the starting world. Its payload matches a source failure,
or the proof identifies a [capacity check](../lean/Omegyu/Compile/Law/Sound/Capacity.lean)
reached by this invocation, the quantity that exceeded the limit, and the
corresponding panic bytes. An explicit source panic can have identical bytes.
The theorem also distinguishes interpreter exhaustion and a prohibited
effect in a static frame. Use [resource evidence](resources.md) to address
funding and allocation requirements.

[Checked.deploy_calls_sound](../lean/Omegyu/Compile/Law/Sound/History.lean)
connects funded creation to consecutive admissible calls on the installed
account. Each call starts from the previous settlement. A reverted call
keeps the prior application storage. `Lifetime.Throughout.finish` carries
a storage property to the last surviving account and sums the gas bounds.

## Prove an invariant across transactions

Use [`Invariant`](../lean/Omegyu/Logic/Invariant.lean) to prove a property
once for the assembled contract. Write the predicate over persistent
fields, installed immutable words and ether balance. The snapshot sets
other fields to their defaults. It makes no claim about other accounts,
the nonce or an intermediate state inside a call.

1. Prove that a successful constructor establishes the invariant from
   empty storage. The deployment address can already hold ether.
2. Show that extra ether alone preserves it. Someone can credit the
   account without calling a handler.
3. Use `invariant_entries` to check every installed method and the receiver.
   It discharges views by their effect law. For each remaining entry,
   prove preservation on success. The handler sees the incoming value
   already credited. The induction hypothesis uses the earlier balance.

[Wrapped's solvency proof](../lean/Examples/Assets/Wrapped/Laws.lean)
bounds the sum of claims for every list of distinct holders by the
contract's ether. [`Covers.update`](../lean/Omegyu/Std/Finance/Covers.lean)
handles a single changed claim without storing a holder list. The
withdrawal proof accounts for the debit before the recipient runs.
While the lock is held, the external model must preserve storage and
cannot spend any more of Wrapped's ether. In a DSL world with Wrapped
installed, [the lock law](../lean/Omegyu/Std/Security/Lock/Law.lean)
establishes storage isolation at any callback depth. The balance
condition remains an assumption.

[`Checked.deploy_invariant`](../lean/Omegyu/Compile/Law/Sound/Invariant.lean)
connects this certificate to successful Prague deployment and every
surviving settlement of an admissible finite history. It uses the
settled EVM balance and the source fields related to the covered slots.
In addition to the compiler premises below, the sender of a call must
differ from the contract. Incoming value and settlement credits must fit
in 256 bits. A revert rolls back the value transfer before refunds and
tips. Intervening activity may change other accounts if it preserves
this account's code and storage and never reduces its balance.
Deletion ends the guarantee for this installation.

See [the Wrapped history proof](../lean/Tests/Invariant.lean) for the
final balance inequality and two examples that cannot satisfy it.

## Check the premises for your contract

- The starting world represents the source state. The deployment, block,
  message, immutable data and calldata satisfy the theorem's representation
  and size conditions.
- Keccak separates the storage inputs used by the execution and avoids
  occupied ranges as specified. [Layout checks](../lean/Omegyu/Lang/Layout.lean)
  establish declared placements. They can't establish a global hash
  collision assumption.
- Reached external calls and creations agree with the source model.
  Include callback effects, returned data, delegation and value transfer.
  The [linked execution results](../lean/Omegyu/Compile/Law/Sound/Linked.lean)
  discharge specific obligations for installed endpoints under their
  network premises. An ABI alone says nothing about token accounting.
- The chain supplies the admitted transaction and block context. The
  [Prague model](../lean/Omegyu/Evm/README.md) executes the transaction.
  The [fixture runner](../lean/testdata/ethereum/README.md) checks concrete
  examples against pinned data. It doesn't establish equivalence with
  every client or validate consensus.

For concrete execution, [OmegyuNative](../lean/OmegyuNative.lean) supplies
`Prague.nativeOracle`. Lean applies the precompile tariff and interprets
the result. Executions trust the [native curve operations](../lean/native/README.md)
and the conversion between Lean and C values. Compiler soundness does
not depend on loading this provider.

## Decide what else to prove

Compiler agreement preserves the behavior you wrote, including an
incorrect business rule. Prove the requirement on the installed handler.
For example, [Escrow](../lean/Examples/Assets/Escrow/Laws.lean) specifies
who receives the balance on either side of expiry. Its token assumptions
matter independently of compiler correctness.

[Tests.ProofBoundary](../lean/Tests/ProofBoundary.lean) checks the
transitive axioms of selected theorems against propositional extensionality,
choice and quotient soundness. This catches changes in trusted dependencies.
It cannot discharge a theorem's premises for a deployment.
