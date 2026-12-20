import Lean.Util.CollectAxioms
import Omegyu.Compile.Resources.Frozen
import Omegyu.Compile.Resources.Symbolic
import Omegyu.Compile.Law.Sound.Linked
import Omegyu.Compile.Law.Sound.Packed
import Omegyu.Compile.Law.Sound.Invariant
import Examples.Assets.Wrapped.Laws
import Omegyu.Compile.Law.Sound.Reservation
import Omegyu.Evm.Prague.Execution
import Omegyu.Logic.Arguments
import Omegyu.Logic.Handler
import Omegyu.Logic.Parts
import Omegyu.Std.Crypto.Groth16.Law
import Omegyu.Std.Crypto.Merkle.TreeLaw
import Omegyu.Std.Crypto.Precompile.GasLaw
import Omegyu.Std.ERC.UUPS.Law
import Omegyu.Std.ERC.Vault.Law.Protocol
import Omegyu.Std.Security.Initializable.KeptLaw
import Omegyu.Std.History.Law
import Omegyu.Std.Immutable.Law
import Omegyu.Std.Security.Restricted.Law

/-!
# Dependencies of the source-to-execution theorems

Check the transitive dependencies of each result, including both branches
of the compiler and the funded history theorem. This guards against proofs
that depend on an admission, native evaluation or a new axiom. Semantic
premises such as hash separation remain in the theorem signatures.
-/

open Omegyu

run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for result in [
      ``Evm.Gas.invoke_grant,
      ``Stmt.ReadOnly.static_eq,
      ``Contract.call_static,
      ``Contract.static_state,
      ``Compile.Network.Invocation.Executed.static_eq,
      ``Compile.gas_equation,
      ``LittleEndian.bytes_pack,
      ``Evm.Gas.Stack.image_eq,
      ``Evm.Gas.Stack.Measure.sound,
      ``Compile.Schedule.words,
      ``Compile.Schedule.inputs,
      ``Compile.Schedule.symbolic,
      ``Compile.Schedule.cases,
      ``Compile.Build.checkStudy,
      ``Std.Groth16.verify_eq,
      ``Std.Groth16.verifier_eq,
      ``Std.Groth16.fixed_eq,
      ``Std.Groth16.reject_alias,
      ``Std.Groth16.BN254.Implements.correct,
      ``Std.Groth16.BLS12381.Implements.correct,
      ``Std.Precompile.Internal.checked_grant,
      ``Compile.checkSizes,
      ``Evm.Gas.Stack.Slice.Holds.update,
      ``Evm.Gas.Stack.Cells.Holds.update,
      ``Evm.Gas.Stack.Cells.empty,
      ``Compile.Schedule.methodBound,
      ``Resources.Axis.accepts_iff,
      ``Compile.Symbolic.allocations_adequate,
      ``Compile.runtime_lowered,
      ``Compile.creation_lowered,
      ``Compile.run_optimised,
      ``Compile.emitted_ends,
      ``Compile.compiled_distinct,
      ``Compile.frame_sound,
      ``Compile.call_sound,
      ``Compile.link_sound,
      ``Compile.deploy_sound,
      ``Compile.deploy_call_sound,
      ``Compile.Checked.call_sound,
      ``Compile.Checked.deploy_calls_sound,
      ``TransitionSystem.Invariant.holds,
      ``TransitionSystem.Invariant.sync,
      ``TransitionSystem.Invariant.history,
      ``TransitionSystem.track_iff,
      ``TransitionSystem.Run.record,
      ``TransitionSystem.Run.erase,
      ``Compile.Checked.installation,
      ``Compile.Lifetime.Installation.invariant,
      ``Compile.Lifetime.Installation.account,
      ``Compile.Lifetime.FeesFit.allowed,
      ``Compile.Lifetime.FeesAllowed.unchanged,
      ``Compile.Checked.deploy_invariant,
      ``Invariant.respond,
      ``Compile.Provider.protects,
      ``Compile.Network.Launch.sound,
      ``Compile.Network.Event.sound,
      ``Compile.Network.Preserves.history,
      ``Std.Settlement.Payments.faithful,
      ``Std.Token.queries,
      ``Std.Token.routes,
      ``Std.Token.payments,
      ``Std.Vault.routes,
      ``Std.Vault.previews,
      ``Std.Vault.Pricing.protects,
      ``Std.Vault.Pricing.launchToken,
      ``Std.Vault.Pricing.launchVault,
      ``Std.Vault.Pricing.funding,
      ``Std.Vault.Pricing.history,
      ``Examples.Wrapped.solvency,
      ``Examples.Wrapped.Callbacks.in_world,
      ``Compile.Lifetime.at_call,
      ``Compile.Lifetime.Throughout.finish,
      ``Compile.Network.Closed.history,
      ``Compile.Network.Closed.linked,
      ``Compile.StorageScope.Field.read_write,
      ``Compile.StorageScope.Field.read_other,
      ``Stmt.Limited.frame,
      ``Surface.Policy.override,
      ``Surface.Policy.otherwise,
      ``Restricted.init_frame,
      ``Restricted.frame,
      ``Contract.installed_withImmutable,
      ``Stmt.run_given,
      ``Method.call_given_installed,
      ``Method.call_reading,
      ``Method.call_unread,
      ``Part.setup_append,
      ``Part.run_join_pair,
      ``Part.methods_append,
      ``Part.run_on,
      ``Part.module_on,
      ``Contract.run_part,
      ``Contract.part_module,
      ``Fn.apply_mapResult,
      ``Method.run_eq,
      ``Module.find_handler,
      ``Contract.handler_mem,
      ``Contract.route_handler,
      ``Contract.receiver_installed,
      ``Contract.receiver_mem,
      ``Std.Initializable.installed,
      ``Std.Initializable.initialized,
      ``Std.Initializable.inventory,
      ``Std.Initializable.separate,
      ``Std.Initializable.Kept.exclusive,
      ``Std.Initializable.Kept.call,
      ``Std.Initializable.Kept.setup,
      ``Std.Initializable.Kept.initialized,
      ``Std.Initializable.Kept.frame,
      ``Std.Initializable.Kept.init_frame,
      ``Std.Initializable.Kept.inventory,
      ``Std.UUPS.launched,
      ``Std.UUPS.launches,
      ``ABI.encode_ok,
      ``ABI.calldata_ok,
      ``Args.group_collect,
      ``Args.collect_group,
      ``Std.Merkle.Inclusion.verified,
      ``Std.Merkle.Perfect.can_prove,
      ``Std.Merkle.Perfect.can_replace,
      ``Std.Merkle.Perfect.replace_leaf,
      ``Evm.Gas.Receipt.budget,
      ``Evm.Prague.height_step,
      ``Evm.Prague.execution,
      ``Evm.Prague.transaction,
      ``Evm.Block.hashAt_ancestor,
      ``Evm.Block.hashAt_outside,
      ``Evm.Prague.History.agrees,
      ``Std.History.read_ancestor,
      ``Std.History.blockHash_ancestor,
      ``Std.History.blockHash_zero,
      ``Compile.Checked.history_sound,
      ``Compile.Reservation.covered] do
    for dep in ← Lean.collectAxioms result do
      unless standard.contains dep do
        throwError "{result} depends on {dep}"
