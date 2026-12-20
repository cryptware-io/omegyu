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

The compiler receives the elaborated statements. The DSL establishes
[evaluation order](style.md#sequence-actions) before this boundary.
The [action tests](../lean/Tests/Order/Actions.lean) check which branches
run and how many times a storage key is computed.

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

For a raw `STATICCALL`, the [coverage premise](../lean/Omegyu/Compile/Law/Lower/Spec.lean)
requires the source and EVM to agree on the child's success flag and
response bytes. [`World.inspect`](../lean/Omegyu/Lang/World.lean) runs
installed code in static mode. Ordinary calls and delegates inherit this
restriction. A child that reaches a prohibited effect fails with empty data,
even if it tries to write the current value. A revert before the effect
keeps its own data. The [static call tests](../lean/Tests/Combinations/Frames.lean)
compare these paths across the source, IR and bytecode.

A [registered child](../lean/Omegyu/Compile/Resources/Network.lean) in a
static frame needs a checked view or an input that fails before dispatch.
[`Contract.call_static` and `Contract.static_state`](../lean/Omegyu/Logic/Wire.lean)
prove that these inputs have the same response in either mode and keep the
state on success. This check is conservative. A writable method can run
without reaching a write on a particular input.

[Checked.deploy_calls_sound](../lean/Omegyu/Compile/Law/Sound/History.lean)
connects funded creation to consecutive admissible calls on the installed
account. Each call starts from the previous settlement. A reverted call
keeps the prior application storage. `Lifetime.Throughout.finish` carries
a storage property to the last surviving account and sums the gas bounds.

## Prove an invariant across transactions

Choose what to observe and which changes to allow. A
[`TransitionSystem`](../lean/Omegyu/Logic/TransitionSystem.lean) has an
initial condition and a relation between the current state, an event
and the next state. Prove the property initially and show that every
allowed outcome preserves it. Use `proof.holds` on any finite run from
an initial state or `proof.after` to resume at a proven checkpoint.
This proves safety. It gives no guarantee that an event eventually
happens or that a particular request succeeds.

### Check the installed entries of one contract

Use [`Invariant`](../lean/Omegyu/Logic/Invariant.lean) for a property of
persistent fields, installed immutable words and ether balance. The
snapshot sets other fields to their defaults.

1. Prove that a successful constructor establishes the invariant from
   empty storage. The deployment address can already hold ether.
2. By default, show that extra ether alone preserves it. Someone can
   credit the account without calling a handler. To assume the balance
   stays fixed outside handlers, use `adjust := Eq`. This restricts which
   histories the proof covers, including fee settlement.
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
returns the installation from a successful Prague deployment and an
invariant of its transition system. Each checkpoint relates the source
fields to the covered slots and reads the settled EVM balance. In
addition to the compiler premises below, the sender of a call must
differ from the contract and incoming value must fit in 256 bits.
A revert rolls back the value transfer before refunds and tips.
`FeesFit.allowed` proves that credits that fit in the balance word meet
the default policy. `FeesAllowed.unchanged` proves equality when the
account receives neither a refund nor a tip.

An environment step can occur before, between or after calls. The
account rules require its code and storage to stay unchanged and its
balance to follow the selected policy. The property holds at these
boundaries. A callback inside a transaction needs its own reasoning.
Deletion ends the guarantee for this installation.

See [the Wrapped history proof](../lean/Tests/Invariant.lean) for the
final balance inequality and two examples that cannot satisfy it.

### Prove a property across registered contracts

A vault can hold more tokens than it records. Anyone can transfer tokens
to its address without depositing them. The [backing property](../lean/Omegyu/Std/ERC/Vault/Law/Backing.lean)
requires the actual reserve to cover recorded assets. It also requires
the share balances to sum to the outstanding supply.
[`Totals`](../lean/Omegyu/Std/Finance/Covers.lean) bounds the sum for
every group of distinct holders and proves that some finite group holds
the entire supply. The group exists only in the proof.

1. Bind each symbolic address to a [provider](../lean/Omegyu/Compile/Resources/Provider.lean).
   It pairs a certified endpoint with a proof of its behavior under
   explicit dependencies. A caller can combine these proofs at any call
   depth. For cycles, prove the joint property at depth zero and show
   that it survives one more level of calls.
2. Define your property over `Stores`, the persistent fields by address.
   Prove `Network.Preserves` for every registered dispatcher. Include
   direct transactions at the dependency. For example, [Token](../lean/Omegyu/Std/ERC/Token/Provider.lean)
   proves that another caller can't debit a holder who never granted
   an allowance. The vault never grants one.
3. Use [`Launch.sound`](../lean/Omegyu/Compile/Law/Sound/Launch.lean)
   for each creation. A successful deployment carries the stores of the
   other contracts through the constructor, including its child calls.
   Match the installed words to the endpoint you register.
4. Apply [`Preserves.history`](../lean/Omegyu/Compile/Law/Sound/Protocol.lean).
   It carries all registered stores across each Prague settlement.
   A revert restores them and still counts toward the gas ceiling.
   The conclusion also covers the stack and memory budgets of each receipt.

[Vault's protocol proof](../lean/Omegyu/Std/ERC/Vault/Law/Protocol.lean)
uses one `Pricing` value for both registrations. `launchToken` reads the
initial supply from the constructor arguments. `launchVault` checks the
asset argument and derives the immutable configuration from Token's
metadata. `history` covers calls to either contract from senders other
than the vault. The addresses must differ. [A third caller](../lean/Tests/Protocol.lean)
can use `protects` to preserve backing without assuming honest payments.

These results cover the registered images while they survive. They
require storage separation, a closed domain of supported invocations,
the external account relation, and the dispatch, replay and funding
premises of each transaction. Linked prices require evidence about actual
child requests. Registration has no effect on deployed code. The proof
doesn't cover arbitrary changes to registered stores between transactions.

### Observe more than one account or track history

[`Checked.installation`](../lean/Omegyu/Compile/Law/Sound/Transitions.lean)
recovers the starting world and source store without choosing an account
policy. Use `Installation.invariant` for a property of any part of that
world. Each call still requires the compiler premises. The proof supplies
agreement with source execution, rollback and resource bounds. Define
the effects of other activity in `Rules.environment` and prove that they
preserve the installation and your property. The default excludes such
activity.

- Use `pullback` to reuse an invariant through a projection. Prove that
  the projection maps initial states and steps to allowed ones.
- Use `sync` for two observations of one world. Both must accept the
  same change. When one contract calls another, prove the effects on
  both or restrict the run to changes that satisfy their frame laws.
- Use `track` to accumulate proof-only data. `track_iff` proves that
  every ordinary execution extends with exactly the fold of its events.
  Use `record` when the update needs the actual before and after states.

The [composition tests](../lean/Tests/Transitions.lean) check an exact
opening balance, the joint reserves of two Wrapped deployments and
actual spending when a request can fill only in part.

## Check a gas-sensitive call

Pass `(meter := some ⟨env.budget, env.access⟩)` to
[`Check.Net.call`](../lean/Omegyu/Check.lean) with a Prague envelope
`env` for the same message. The budget is the gas available at the first
instruction, after intrinsic gas. The [test harness](../lean/Tests/Combinations/Harness.lean)
also runs the complete transaction to check admission and the result.

The [metered comparison](../lean/Omegyu/Check/Meter.lean) runs the root
bytecode first. For each child it records the request, grant, entry
journal and whether the child ran out of gas. Each frame has its own
sequence. A retry can have different costs even when the calldata and
the requested gas are identical. [`Gas.invoke_grant`](../lean/Omegyu/Evm/Gas/Frame/Law.lean)
proves that each recorded grant follows the fork's forwarding rule and
includes the value stipend when applicable.

The source computes its own replies and effects. Only a matching request
can use a recorded gas failure. The IR runs child bytecode from its own
snapshot with the recorded grant and journal. A mismatched IR request or
an exceptional halt in the root fails the comparison. Without a meter,
the source and IR assume installed children have enough gas.

This compares observations on one input. It doesn't derive gas costs
from source alone or extend the compiler theorem to unfunded execution.
See the [retry and storage tests](../lean/Tests/Combinations/Calls.lean)
for zero gas, access lists, rollback and delegated execution.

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
