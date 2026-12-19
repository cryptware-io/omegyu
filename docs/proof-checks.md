# Proof regression cases

These tables record changes that earlier checks rejected. Use them to
select a negative control when editing a law. They report observations
from individual experiments. They do not certify the current checkout.
First check the original module. Change one well-typed operation, check
the named proof, and restore the operation before checking it again.

See [compiler soundness](architecture.md), [resource bounds](resources.md)
and the [axiom check](../lean/Tests/ProofBoundary.lean). New laws keep
their controls beside the theorem.

## Precompiles

| Change | Rejected by |
|---|---|
| Use an empty registry or discard the fixed witness | `Table.Bills.registered`, `Table.Bills.fixed` |
| Supply an output bound only for the registry | `Table.Bills.output` |
| Drop the inspection or tariff equality | `Analysis.fold_eq`, `Stack.checked_eq`, `Symbolic.forCalls` |
| Always select the receiver when changing providers | `Compile.infer_eq` |
| Use the runtime to transfer a constructor estimate | `Certified.forCalls` |
| Price an empty payload at a reached native site | `Handles.native` |
| Reuse the hash certificate with `.interpreted` | `forCalls` requires equality of the tariffs |
| Subtract one from child spending | `Priced.partition` |
| Read a different input or output operand | `message_boundary`, `writes_sound` |
| Reduce SHA-256's per-word price or the KZG output ceiling | `nativeCost_sound` |
| Cap BN254 addition at its success cost on invalid inputs | `nativeCost_sound` |
| Shift the byte source by one | `Memory.getD_write`, `Memory.read_written` |
| Preserve an overlapping cell or a stale return-buffer relation | `Cells.Holds.keep`, `Cells.Holds.update` |
| Drop an alignment alternative or shorten an array stride | `Value.Holds.align`, `Value.Holds.mul` |
| Ignore a registered address, accept oversized bytes, or treat signature rejection as exceptional | `Table.active`, `Rule.size`, `Rule.invalid` |
| Leave a bad signature unresolved or accept one gas short | `optional_empty`, `short` |
| Refund malformed inputs or return successfully after failed validation | `malformed`, `rejected` |
| Debit an extra gas or lower the exceptional maximum | `returned`, `settlement` |
| Raise the minimum charge or dispatch by the storage account | `billed`, `Table.billed` |
| Lower the proven byte ceiling by one | `Table.output` |
| Admit v = 29, reduce SHA pricing, or raise BN254 multiplication or pairing prices | `bad_v`, `words_price`, `curves`, `pairs` |
| Read three round bytes, raise the KZG charge or accept trailing KZG data | `rounds`, `kzg`, `bad_lengths` |
| Lower the long exponent factor, cap all replies at 64 bytes or deduct an extra gas before computing the identity ceiling | `exponent_price`, `modulus_fits`, `fits` |
| Remove one gas from the complete DoubleHash bill | `GasCost.cost` |
| Reject even valid 64-byte points or return false on the empty pairing | [`accepts_iff`, `empty_pairing`](../lean/Omegyu/Evm/Prague/Precompile/ComputeLaw.lean) |
| Leave underfunded requests unresolved or admit z equal to the scalar modulus | `insufficient`, `Kzg.noncanonical` |

## Reply size

| Change | Rejecting theorem |
|---|---|
| Omit unused gas returned to the caller | `Priced.partitionAt` |
| Require every remaining grant to be positive | `Priced.partition` |
| Drop preservation of the empty program | `collect_map` |
| Require preservation only for empty continuations | `fold_map` |
| Skip the second price when prepending an instruction | `fold_pair` |
| Take the larger of two sequential copy rates | `ReplyCost.eval_seq` |
| Reverse the inequality on baseline memory | `weaken` |
| Forget fixed memory on an ordinary operand | `recost` |
| Reserve only 31 bytes per word or round the offset down | `recost` |
| Charge two gas per copied word | `priced` |
| Drop fixed work on one branch | `member` |
| Ignore the prefix price or round a visible buffer down | `visits` |
| Allow one extra word under the same ceiling | `byReply_sound` |
| Always charge the parent at depth zero | `Build.boundedByReply` |
| Add a gas unit beyond the installation reserve | `Build.creationByReply` |

## Subtree costs

| Change | Rejecting proof |
|---|---|
| Look for the returning frame at depth plus one | `Fork.run_output` |
| Ignore the instruction's call when counting | `first`, `children` |
| Take the smaller call count at a branch | `member` |
| Allow only one child charge regardless of count | `children` |
| Drop child gas and peaks from the frame | `FrameCost.Covers.total` |
| Claim a zero-length reply for every frame | `Stack.formula_sound` |

## Linked implementations

| Change rejected in isolation | Rejecting proof or check |
|---|---|
| Omit the 63/64 clipping term | `Demand.funded_iff` |
| Substitute an empty child bill | `MethodCost.compose` |
| Compare only code lengths or allow one less unit of actual gas | `BackedBy.sound` |
| Drop the forwarded amount from a capped call | `MethodCost.capped` |
| Link a 30,000 request to the 80,710 withdrawal | `Tests.Gas.Network.insufficient` |

## Receipts

| Change rejected in isolation | Rejecting proof |
|---|---|
| Omit the immutable suffix from the installed code | `MethodCost.measure` |
| Drop the intrinsic charge | `MethodCost.receipt` |
| Fund only the caller's own gas | `Closed.linked` |

## Compiled images

| Change | Rejected by |
|---|---|
| Drop an index entry, admit duplicate keys or invert membership | `Index.insert`, `Index.has` |
| Drop a dispatch row or use a different analysis depth | `Build.covers` and `certificate` |
| Read the suffix from zero or double the immutable length | `prefix_iff`, `Build.installed` |
| Reject a billed execution or drop the execution equation | `Build.billed`, `Bill.exact` |
| Test a method against deployment or accept an absent method | `Index.honored` |

## Dispatch

| Change | Rejecting theorem |
| --- | --- |
| Drop the unknown-selector row | `classify_mem` |
| Exclude empty input without a receiver or shift the selector by one byte | `classify_selects` |
| Reject an installed receiver | `classify_refused` |
| Reverse selector exclusion or treat zero OR zero as positive | `Value.Holds.apart`, `Value.Holds.bitor` |

## Resource limits

| Change | Rejected by |
|---|---|
| Count one extra affordable word | `Memory.affordable` |
| Take the larger gas cost for sequential fragments | `Bounds.Covers.seq` |
| Reduce the protocol stack limit by one | `Bounds.universal` |
| Count the parent's instructions again as children | `History.split` |
| Enter a child at its parent's depth | `settlement_depth` |
| Ignore child expenditure in the additive formula | `Budget.plusCalls` |
| Combine additive ceilings as a fixed total | `GasLimit.seq_le` |
| Include root instructions in `otherGas` | `Receipt.gross_split` |
| Drop uniqueness from the inventory condition | `Contract.ResourcePlan.unique` |
| Drop the memory override | `Limits.matches_fill` |
| Ignore code deposit in the constructor allowance | `Certified.creation_grant` |
| Treat a method limit as a receiver limit | `Certified.method` |
| Decrease the inferred additive limit by one | `fits_callBudget` |
| Omit Wrapped's receiver | `Wrapped.budgets` |
| Check the executable prefix alone, leaving off immutables | `Installed.ensures` |

## Shared paths

| Change | Rejected by |
|---|---|
| Accept an entry one instruction too high or use the hash alone | `Memo.lookup` |
| Discard a sibling or turn a successful hit into failure | `Memo.run`, `fold_eq_shared` |
| Change the executable index only, shift a position or drop a lookup | `positions_eq_indexed`, `locate`, `present` |
| Swap warm slots for accounts or reuse a live name | `Holds.compact` |
| Clear all access facts including the stack at a destination | `Represents.atJoin` |
| Lower an inclusive upper bound by one | `Value.Holds.atMost` |
| Accept a suffix one step too deep or compare a cached state with itself | `Memo.lookup` |
| Swap the join operands or drop the right one | `Memo.run` when joining a list |
| Keep only the right height | `Memo.run` when proving stability for the combined result |
| Drop the current instruction or omit its step in the height | `Memo.run` when closing a node |
| Return an empty estimate on failure or failure on success | `fold_eq_shared` |

## Size formulas

| Change | Rejected by |
|---|---|
| Omit the first byte of a word or reverse the indexing order | `Units.range`, `Units.monotone` |
| Move the word one byte or change the required head pointer by 32 | `WordAt.load`, `Walk.observe` |
| Drop the last region or choose bucket zero for every input | `Walk.cover` |
| Replace every upper endpoint by its lower endpoint | `Cell.contains` |
| Increment a coordinate or allow one extra byte in the encoding premise | `Walk.Encodes.read`, `Walk.observe` |
| Skip the first point in a custom region or check only the high corner for inference | `passed`, `covers_box` |
| Subtract a line's slopes instead of adding them | `Line.lower` |
| Shift each argument of a size lookup by one | `Symbolic.limit_iff` |
| Drop a word from the second tail offset or swap the formula's byte lengths | `Multi.quote_inputs` |
| Accept every estimate or ignore a declared ceiling | `inferFamily`, `Curve.honored` |
| Quote on length alone or use the following count | `quote_iff`, `quote_inputs` |
| Select doubled calldata or use its capacity result | `inspect`, `adequate` |
| Omit intrinsic gas, substitute receiver capacity or use a zero child grant | `bounded`, `call_sound`, `handles` |
| Lower the DoubleHash base, stack or memory by one | `certify_method` at zero bytes |
| Raise the DoubleHash base by one while retaining the same equation | `message_bound` |
| Reduce the DoubleHash bound on the compiled image by one | `scheduled` |
| Claim another program, select case zero or forbid singleton intervals | `Schedule.symbolic`, `Schedule.cases`, `Build.checkStudy` |
| Change inferred loop work from 124 to 123 per element on the earlier image | `equation`, `schedule` |
| Change 98 to 97 per element on the image with reused loop facts | `equation` |
| Change 96 to 95 per element after stack scheduling | `equation` |

## Input and memory

| Change | Law |
|---|---|
| Raise the lower endpoint or the singleton value | `Holds.lower`, `inside` |
| Treat touching intervals as strictly ordered or compare zero with the wrong threshold | `Holds.lt`, `Holds.iszero` |
| Understate the maximum for addition, subtraction, shift or bitwise AND | `Holds.add`, `Holds.sub`, `Holds.shl`, `Holds.mask` |
| Look up a neighbouring word, change a condition offset or shift it on entry | `Input.Holds.read`, `wordAtMost_iff`, `wordEq_iff`, `input_holds` |
| Remove the route permutation requirement | `Complete.unrestricted` |
| Shift a read during expansion or permit one byte beyond the copy | `read_touch`, `read_copy` |
| Accept a partial word, shift the copy source or use the maximum copied length | `Slice.copied` |
| Refine the wrong stack entry, prepend a zero to the load or retain facts through writes | `loaded`, `localEffects`, `advance_sound` |
| Reduce the ten-element work bound by one | `inferred` |

## Bytecode analysis

| Change | Rejected by |
|---|---|
| Skip the first instruction or its continuation in a partition | `Priced.partition` |
| Classify a revert as an exception or a return | `Exit.failed_iff`, `Sound.classifies` |
| Keep only one branch in the outcome join | `Outcomes.left`, `Outcomes.right` |
| Omit the exceptional case or ignore the current halt | `Outcomes.possible`, `Analysis.partition` |
| Look up only the return case or always start at the receiver | `Installed.byExit` |
| Lose a stack identity, advance the wrong fresh index or discard a stack move | `Valid.name`, `Holds.extend`, `Shape.advance` |
| Mark the wrong account or record zero as the stored word | `Holds.record` |
| Treat a load as zero or preserve storage facts across a callback | `Holds.load`, `Holds.follow` |
| Leave the stack unchanged for moves or overwrite every result with gas | `shape`, `observed` |
| Cap clean sets at 2,900 or forget to match the key | `write_bound`, `Valid.current` |
| Charge a cold slot or account as warm | `Valid.refine`, `Valid.account` |
| Lower the sentry to 2,300 or remove its premise | `Valid.refine`, `Upper.work_bound` |
| Subtract one from the refined price or hide an invocation | `Holds.priced`, `price_invokes` |
| Omit the first tracked successor | `Tracked.sound` |
| Expose an extra return byte or allow only 31 bytes per allocated word | `plan`, `child_output` |
| Reduce an interval ceiling by one or keep old buffer facts | `Holds.upper`, `Holds.expire` |
| Increment the shifted selector or allow equality as a strict comparison | `Holds.shr`, `Holds.lt` |
| Read the next stack index or allow copying the full reply from offset one | `Related.cons`, `copyable_valid` |
| Model EQ as inequality or resume with old buffer facts | `model`, `Holds.operate` |
| Ignore fall-through or accept every jump target | `conditional`, `resolved` |
| Assume a zero grant for the reply or ignore the foreign ceiling | `Stack.sound`, `Replies.ofBound` |
| Require five bytes on entry or let three select a method | `input_holds`, `Route.method_iff`, `Route.billed_iff` |
| Compare an estimate to itself or clear creation code after checking | `verifyRules`, `Budgets.compile` |

## Funding

| Change | Rejected by |
|---|---|
| Add one to the required bill or omit child costs when funding | `Covers.required`, `Installed.funded` |
| Assume the result is never exceptional when lifting the frame to a receipt | `Installed.ensures` |
| Drop the first entry or price every entry as the receiver | `Inspector.inventory`, `Installed.profile` |
| Treat every verification result as a pass | `Inspector.requireReport` |
| Grant the receiver 20,001 or declare only 88,862 local gas | `Examples.Wrapped.Resources.verified` |

## Analysis

| Change | Rejected by |
|---|---|
| Omit expansion when accepting a local gas limit | `permits_iff` |
| Choose the lower branch cost | `Covers.join_left` |
| Use maximum work on a sequential path | `prepend` |
| Ignore exceptional termination in the funding premise | `Estimate.funded` |
| Price SSTORE at 20,000 even on a cold slot | `charge_le` |
| Ignore the output region on CALL | `reach_le` |
| Give a value call no room for its stipend | `grant_le` |
| Understate a possible grant by one | `Priced.cons` |
| Drop the first successor or ignore later branches | `Analysis.safe`, `Analysis.member` |
| Compare a result to its own budget instead of the declared one | `Inspector.verifyRules` |

## Transaction histories

| Change | Rejected by |
|---|---|
| Ignore outside balances, reset the contract balance, reuse transient slots or start with a log | `Outside.balances`, `Persistent.entry` |
| Read transient slots for persistent data or seed nonzero transient storage | `Represents.persistent` |
| Keep the pre-creation account or ignore the value transfer | `Opens.initial`, `Resident.enter` |
| Ignore a storage change or inspect the code at address zero | `Persistent.move`, `Resident.move` |
| Drop code during fee reservation, ignore deletions or delete the sender unconditionally | `Preserved.reserved`, `deletions`, `Preserved.finalize` |
| Treat every account as retained or use the created set for deletion | `Resident.checkpoint` |
| Forget the previous storage or immutable suffix | `Call.sound` |
| Discard a successful write or reset storage after a revert | `advance` |
| Pass the rollback world forward, omit an observation or stop after a revert | `calls`, `at_call` |
| Clear constructor writes or accept a successful receipt for a source failure | `follows` |
| Report a free collision or omit the deposit from funding | `Deployment.opening`, `Checked.deploy_calls_sound` |

## Creation

| Change | Rejected by |
|---|---|
| Omit creation value, drop the sender nonce bump or roll back a collision before payment | `prepared` |
| Enter at the sender or inspect the runtime prefix | `Deployment.frame`, `Deployment.reference` |
| Ignore child gas on success | `children_le` |
| Reserve 31 bytes per immutable word or 199 gas per byte | `Deployment.settle` |
| Set transaction origin to the contract | `Deployment.metered` |
| Omit the deposit from the estimate or count child spending twice | `Deployment.grant` |
| Charge zero for the children of an additive constructor | `Checked.deploy_calls_sound` |
| Read the next depth after deposit | `History.usage_deposit` |
| Test the stack against the memory ceiling | `Deployment.metered` |

## Capacity

| Change | Rejected by |
|---|---|
| Write another register | `Describes.put` |
| Take the smaller argument bound or cursor | `Arrival.Holds.merge` |
| Ignore an earlier path or a jump, or erase a saved binding | `Accepts.add`, `Resolved.jump`, `Resolved.restore` |
| Skip a transfer, lose a yield or fail to restore a shadowed label | `carry`, `walk_safe` |
| Reset a cursor at a join, forget an allocation or drop the arguments | `walk_safe` |
| Discard a possibly taken arm or accept an unchecked limit | `walk_safe`, `carry` |
| Update the wrong register, subtract for addition, or read calldata at zero | `Describes.put`, `binary_holds`, `value_holds` |
| Understate the cursor or drop a byte of alignment padding | `Below.address`, `Below.reserve` |
| Allow the end or minimum at 2⁶⁴ or omit the increment at 2²⁵⁶ | `fits_sound` |
| Bind from the second word, reverse arguments, or prove the exit only on an empty state | `Describes.bind`, `arguments`, `turns_safe` |
| Skip a possible arm, loop body or capacity failure | `check_safe` |
| Reuse a stale cursor after a loop, join or procedure return | `check_safe` |
| Forget an allocation or procedure arguments, or assume unknown values are zero | `check_safe` |
| Force a zero entry cursor or check only one sharing mode | `verify_sound` |
| Ignore route inputs or inventory, or analyze runtime instead of creation | `adequate`, `inventory`, `constructor_sound` |

## Child frames

| Change | Rejected by |
|---|---|
| Store a different address or omit the child settlement | `lookup_install`, `Edge.executed` |
| Approve every known or every unknown target, or cover only the root | `Ready.children` |
| Ignore declared result and mutability, or skip collision checks | `Ready.respond` |
| Price empty data, or check another conditional input | `Checked.endpoint`, `Symbolic.endpoint` |
| Drop funding or mode, or replace the runtime by creation code | `Link.handles` |
| Use the parent's entry depth for the child's source state | `Link.sound` |
| Reset depth at optimization, assembly, emission or the runtime | `check_sound`, `assembled_iff`, `emitted_frame`, `frame_sound` |
| Replay an allocation at a different depth | `reached` |
| Allow static writes or a value of one on a static CALL | `Stack.model` |
| Commit a success in place of a revert | `boundary`, `Boundary.rollback` |
| Reuse the parent depth or restore the transaction snapshot | `resolve` |
| Admit a local grant one gas short | `Handles.bytecode` |
| Drop the route's static permission | `Checked.handles` |
| Admit a native fee one gas short or return success on malformed input | `Table.agreement` |

## Replay

| Change | Rejected by |
|---|---|
| Discard a successful post-world | `closed` |
| Drop returned gas, add gas between steps or ignore a changed child continuation | `Local.restores` |
| Inspect GASPRICE instead of GAS or skip the guard | `replayable_local`, `checked_local` |
| Substitute the second operand or advance GAS by two bytes | `consumed`, `gas_pc` |
| Ignore the initial transfer or the immutable suffix | `Installed.frame` |
| Transfer zero during call preparation evidence | `prepared` |
| Drop prior logs on rollback or claim the revert succeeded | `Matches.settled` |
| Assume every allocation fits without evidence | `Installed.metered` |
| Omit the child bill or discharge external agreement unconditionally | `Checked.call_sound` |
| Require every join to call or exclude a zero grant from calls | `Analysis.solved`, `Stack.sound` |
| Use the receive estimate for every rule | `Report.estimate` |

## Storage and memory

| Change | Rejected by |
|---|---|
| Omit the prior word, restore the wrong word or compose with the wrong prior value | `Changes.recorded`, `unchanged`, `overwrite` |
| Ignore the baseline or let a write change an independent observation | `Changes.replay`, `preserve` |
| Journal against zero, apply the wrong region or assume only baseline agreement | `Machine.put_put`, `snapshot_reads`, `snapshot_put` |
| Accept one arm, a different region, a shadowed key or a call | `Remember.run_overwritten` |
| Check the value as a key or forward the key as the value | `run_commit`, `run_store` |
| Ignore address dependencies or retain symbolic words across a possible overlap | `Fact.holds_set`, `holds_write` |
| Accept a different literal address or ignore the symbolic address | `Known.word?_eval`, `loaded?_mem` |
| Admit partial words or read both buffers at the first address | `span?_eval`, `Memory.read_words` |
| Compare only word counts for hash reuse or copy elimination | `hashOf?_mem`, `sameBytes_eval` |
| Remember zero after a read or check zero bytes before removing a copy | `refines_walk` |

## Optimization

| Change | Rejected by |
|---|---|
| Allow a shadowed key, a different region or a different key | `Remember.run_store` |
| Add instead of subtracting to test disagreement | `Expr.test_zero` |
| Require all failures together | `Code.run_joined` |
| Relate a zero sum to equal words | `U256.sub_eq_zero` |

## Fork rules

| Well-typed change | Rejecting proof |
| --- | --- |
| Add one to each implementation rate or subtract too much in the specification | `Implements.reprice` |
| Credit an extra refund when selecting a decoder | `Implements.dispatch` |
| Leave disabled instructions active | `Prague.restrict` certificate |
| Treat a disabled instruction as STOP or consume two bytes | `rejected` |
| Raise PUSH0, change the child byte or restore the old refund cap | `Tests.Gas.Fork.price`, `nested`, `refund` |
| Disable a different byte, including a different push width | `activation`, `boundaries` |
| Raise the deposit, lower the floor or replace GAS with ADDRESS | `deposit`, `admission`, `remaining` |
| Move the new native address from 42 to 44 | `native` |

## Compiler targets

| Change | Rejecting check |
| --- | --- |
| Permit every disabled byte or require an unrelated terminal step | `Target.restrict`, `Target.prague` |
| Ignore the current byte's predicate or drop the predicate from assembly | `decodesFrom_permitted`, `assembleChecked_ok` |
| Lower runtime or constructor with default prices | `compile_inv`, `link_inv` |
| Use default assembly prices or skip availability | `assembled_ok` |
| Assert that the whole creation image is the runtime | `compiled_compatible` |
| Substitute a Prague artifact or oracle for the synthetic revision | Lean type checker |
| Use the default decoder for jump analysis | `jumpdests_eq` |
| Advance a boundary by one byte or accept STOP as a destination | `boundary_walk`, `jumpdests_iff` |
| Compare the second jump table one byte too far ahead | `jumpdests_congr` |
| Begin decoding at position one | `Asm.prefix_boundary` |
| Put appended data before the executable prefix | `Compatible.jumpdests` |

## Memory and stack

| Change | Rejecting check |
| --- | --- |
| Grow to the offset for length zero, or round down | `grow_le` |
| Drop the first interval | `expand_le` |
| Charge the old allocation twice | `quote.paid` obligation |
| Divide the quadratic term by 1024 | 23-word price of 70 |
| Round a touch with 30 in place of 31 | `Memory.size_touch` |
| Write MCOPY into the old memory | `plan` |
| Skip the caller's reply allocation on resume | `Scene.size_resumed` |
| Reject equality with the stack or memory cap | `overflows_iff`, `allows_iff` |
| Push the call result twice | `operate` |
| Omit the reply range from a call | [STATICCALL quote](../lean/Tests/Gas/Memory.lean) of 70 |

## Prices

| Change | Rejecting check |
| --- | --- |
| Count groups of seven exponent bits | `significantBytes_le` |
| Reduce the reset refund, or add a second refund when undoing a clear | `Store.change` |
| Charge 101 per warm write | `Store.net` |
| Forget a newly accessed account or key | `Journal.account`, `Journal.slot` |
| Change the cold premium on a read or write | `read_write` |
| Allow SSTORE with 2,300 left, or subtract the signed refund | `store_price` |
| Double charge the stipend, or charge for creating an account on CALLCODE | `message_price` |
| Make JUMPDEST free | `zero_base` |
| Skip the minimum budget check | `Quote.within` |

## Frames

| Change | Rejecting check |
| --- | --- |
| Omit stipend from grant | `splitGas` |
| Skip the external charge, deposit, child or first step | `outside`, `finish`, `child`, `record` |
| Omit the list of external bills | `decomposition` |
| Take a minimum for the peak | `peak_le` |
| Reserve 1/65 or forward one more than requested | `reserve`, `Split.call` |
| Accept a call at the depth limit | `depth_refusal` |
| Treat creation collision as ordinary refusal | `collision` |
| Forget the creation target on rollback | `creation_entry` |
| Use the old storage for a newborn | zero original slot for a fresh address |
| Leave one wei, or clear an old contract paying itself | `destroy_other`, `destroy_self` |
| Demand a surplus for deposit, or allow 24,577 bytes | `deposit_cost`, `deposit_failure` |
| Book external gas as known gas | `foreign_cost` |
| Ignore active memory | `Quote.successors` |
| Return the pre-charge GAS value | `gas_word` |
| Add the recursion index to the call depth | `run_unique` |
| Misclassify a short budget or stack underflow | `short_budget`, `underflow` |

## Transactions

| Change | Rejecting check |
| --- | --- |
| Price a zero byte at 5 or a listed key at 1,800 | `data_cost`, `access_cost` |
| Bind all listed keys to the destination or omit the beneficiary | `slot_access`, `account_access` |
| Drop message calldata | `payload` |
| Omit intrinsic gas, increase the cap or apply the refund twice | `balance`, `cap`, `equation` |
| Omit the blob fee | `fee_balance` |
| Retain one unit of refund on failure | `unsuccessful` |
| Report low intrinsic budget as insufficient funds | `insufficient` |
| Run empty code as an implicit STOP | `no_code` |

## Prague specification

| Mutation | Rejecting theorem |
| --- | --- |
| Change a DIV rate, CALLCODE arity or PUSH width | `formats` |
| Increase the output height of instructions or resumed calls | `leaves`, `operate` |
| Exclude the stipend from the gross value surcharge | `gross_charge` |
| Raise the dirty write charge or lower the clear refund | `write_cost`, `write_refund` |
| Omit the SELFDESTRUCT beneficiary or read the wrong forwarding word | `journal_effect`, `controls` |
| Move the CALL reply offset or drop the MCOPY source | `plan` |
| Change the quadratic divisor to 511 | `expansion` |
| Lower the SSTORE sentry or reserve 1/63 | `instruction`, `forwarding` |
| Raise creation intrinsic gas, allow a quarter refund or change the blob gas units | `intrinsic_eq`, `billing`, `receipt` |

## Concrete bills

| Change | Rejecting proof |
| --- | --- |
| Compare transient keys only by address | `Std.LawfulEqCmp cellOrder` |
| Add one gas, use the stack as memory or omit external calls | `Gas.measured` |
| Replace the cold destination by a warm address or raise the forwarded grant | `Tests.Gas.External.price` |
| Start the repeat call in the pre-addition world | `Examples.ExplicitLayout.GasCost.cost` |

## Execution

| Well-typed change | Rejecting proof |
| --- | --- |
| Substitute SUB for ADD, DIV for SDIV or TSTORE for SSTORE | `Semantics.implementation` |
| Substitute STATICCALL for DELEGATECALL or CREATE for CREATE2 | `Semantics.implementation` |
| Observe two extra units on GAS | `Semantics.observed` |
| Preserve the sender balance on destruction or credit the beneficiary twice | `destroy_effect` |
| Report a static value transfer for a forbidden destruction | `halt_failure` |
| Skip code deposit on creation | `resolution`, `settlement` |
| Give a collision its entire grant back | `settlement` |
| Resume a caller with one extra unit | `derive` |
| Record the wrong depth on an ordinary instruction or invocation | `paid_step`, `invoked` |
| Record the next PC on an exceptional halt | `execution` |
| Require one extra unit of starting refund credit | `transition` |
| Turn REVERT into a successful return | `closed` |
| Drop the creation deposit or discard the rollback journal | `joined` |
| Require an extra unit in the child grant | `invocation` |
| Warm the sender in place of the target, retain transient storage or start at depth one | `prepared` |
| Use the sender as the receipt target | `conformance` |
| Require empty code to return more gas than its grant | `source` |

## Linked calls

| Change | Proof that rejected it |
|---|---|
| Read transient slots from persistent storage | `Describes.move`, `local_iff` |
| Use host immutables during delegation | `Binding.delegate` |
| Drop raw revert data | `Binding.read`, `Read.agrees` |
| Leave the caller in the callee's account | `Binding.respond`, `Direct.answers` |
| Accept a grant one unit below the quote | `Endpoint.Link.handles` |
| Replay at the sender's address | `Closed.call_sound` |
| Skip a registered delegate's obligations | `Boundary.interacts` |
| Leave registered code unconstrained | `Loaded.move`, `Loaded.present` |

## Execution assumptions

| Change | Proof that rejected it |
|---|---|
| Omit the element stride | `Within.item` |
| Stop at a mapping key | `Shape.container_eval` |
| Merge the regions or retain the smaller extent | `union` |
| Omit the range at a storage access | `holds_touch` |
| Skip a load or skip a store | `Requirements.audit` |
| Exclude the last accessed word | `Reservation.check` |
| Lose the earlier ranges in a merge | `Requirements.checks_merge` |
| Drop a call's ranges or carry its input state forward unconditionally | `observations_iff` |
| Reverse the deletion condition after deployment | `Lifetime.requirements_iff` |

## Nested values and recursive nodes

| Change | Rejected by |
|---|---|
| Require every start to have zero padding | `Fits.earlier` |
| Admit one bit past the word or one more tag than fits | `Tight.scalar`, `Tight.tag` |
| Reverse successive requests or accept just one alternative | `Tight.seq`, `Tight.overlay` |
| Overlay product fields or omit a sum discriminator | `Fields.Tight.cons`, `Fields.Tight.sum` |
| Lose the last vector element, require eight flag bits or keep a flag as a separate word | `layout_tight` |
| Add one word to the measured image or use a full word for a narrow child | `Format.storage_le_iff`, `Measured.child` |

## Storage packing

| Well-typed change | Rejected by |
|---|---|
| Extend a group by one bit or understate a member's length | `Part.fits` |
| Require only distinct starts | `Part.read_other` |
| Read or write one bit too high | `Part.read_take`, `Part.read_put` |
| Shift expression extraction or insertion by one | `Part.extract_eval`, `Part.replace_eval` |
| Load from zero or start a shared update from zero | `Focus.Models.load_run`, `Focus.Models.set_run` |
| Narrow full-width values as children or encode zero | `layout_unconditional`, `layout_roundtrip` |

## Sequential packing

| Well-typed change | Rejected by |
|---|---|
| Skip a usable word, split a scalar, or permit an end at bit 257 | `earliest`, `fits`, `minimal` |
| Read the next slot or insert zero | `bit_read`, `replace_eval` |
| Widen the index limit, invert a flag, or decode signed values as zero | `child`, `bool`, `int` |
| Accept one total field, check only one guard, or erase side data | `total`, `test_eval`, `keep_eval` |
| Drop the first write, rewind on write, or rewind on read | `read_put`, `replace_eval`, `extract_eval` |
| Remove a tag bit or reserve the smallest alternative | `tagWidth_le_iff`, `unpack_congr` |
| Omit a payload, increment a stored tag, or compare with the next tag | `gather_insert`, `inject_eval`, `recover_eval` |
| Read element zero for every vector index | `project_eval` |
| Duplicate the first word or skip a word on projection | `prefix_values`, `inputs_eval` |
| Zero the packed image, change the overflow panic, or shift the decoder | `decode_encode`, `pack_refused`, `unpack_eval` |

## Recursive storage and ranges

| Well-typed change | Rejected by |
|---|---|
| Shift the leaf by two or exchange the branch children | `leaf_bits`, `branch_bits` |
| Claim rejection from 63 bits | `refuses_large_child` |
| Skip a conditional field when the tail is total | `Fields.test_eval` |
| Merge comparisons with XOR or a non-power-of-two limit | `Expr.step2_eval` |
| Descend through AND, reverse the shift bound or ignore holes in masks | `Expr.includes_le`, `Op2.most_eval`, `Facts.ranged_eval` |

## Compiler agreement

| Checked mutation | Proof that rejected it |
|---|---|
| Permit equality when comparing jump ranks | `Explored.shrinks` |
| Skip the progress check in exploration | `explore_ok` |
| Permit non-decreasing fuel in `Shorter` | `Reach.thenShorter` |
| Charge zero steps for an optimised step | `Horizon.cases'` |
| Assume only the optimised frame is good | `one_stretch` |
| Check the decoder against the pre-optimisation code | `assembled_iff` |

## Root placement

| Kernel-checked law | Rejected change with a passing control |
|---|---|
| `Layout.For.inferred_default` | Place an unpinned root at zero |
| `Layout.For.extend_base` | Drop unused reservations for empty applications |
| `Tests.RelativeLayout.placed` | Move the constructor-only field from slot 9 to 10 |

## Inferred handlers

| Law | Rejected change |
|---|---|
| [`Code.block_expr` and `Code.block_unit`](../lean/Omegyu/Logic/Simp.lean) | Let the action run directly, removing the statement boundary. |
| [`Expr.literal_def`](../lean/Omegyu/Logic/Simp.lean) | Encode the zero of the wire type for every source value. |
| [`Expr.fst_def` and `Expr.snd_def`](../lean/Omegyu/Logic/Simp.lean) | Replace the corresponding projection with zero. Selecting the other member on a pair of equal types also failed. |
| [`Expr.ofNat_fixed`](../lean/Omegyu/Logic/Simp.lean) | Increment the literal before constructing its bytes. |
| [`Stmt.ReadsTo.resume`](../lean/Omegyu/Logic/Effect.lean) | Admit an arbitrary statement before the continuation. Resuming in the empty state also broke the conclusion. |
| [`Quorum.vote`](../lean/Examples/Access/Quorum/Laws.lean) | Write the contract's approval in place of the caller's. |

## Arguments, Merkle paths and opcode effects

| Changed behavior | Proof that failed |
| --- | --- |
| Encode an empty argument list or drop the selector | `ABI.encode_ok`, `ABI.calldata_ok` |
| Run a part's constructor twice when its arguments come from others | `Part.setup_on` |
| Reject the last valid leaf or reject every opening | `Inclusion.verified`, `Perfect.can_prove` |
| Store the successor of the supplied word | `Perfect.replace_leaf` |
| Add a stack word to the expected height or classify JUMP as JUMPI | `height_unbounded`, `control` |

## Installed methods and consecutive calls

| Change | Proof that failed |
| --- | --- |
| Set the caller to zero or replace a supplied argument with the default | `Method.run_eq`, `Fn.apply_mapResult` |
| Remove parameter names or rename the receiver | `Module.find_handler`, `Contract.receiver_installed` |
| Put the initializer after the part's methods | `Initializable.installed` |
| Read the parent for every height | `History.blockHash_zero` |
| Omit the transaction gas floor | `Receipt.budget` |
| Clear the store on failure or discard the sum of ceilings | `Throughout.finish` |

## Installed values and parts

Each row was checked against a changed copy of the defining module, with
an unchanged copy as the control. The law modules keep the same records.

| Change | Proof that failed |
| --- | --- |
| Drop a storage write or run a loop zero times when code moves to another installed value | `Stmt.run_given` |
| Keep the installed words in `Context.withInstalled` | `Stmt.run_given` |
| Run the second constructor first when both parts install a value | `Part.run_join_pair` |
| Drop the constructor of a part that installs nothing | `Part.run_join_right`, `Part.run_join_none` |
| Run the second constructor first when it installs nothing | `Part.run_join_left` |
| Put the second part's methods or cells first | `Part.methods_append`, `Part.cells_append` |
| Drop a part's cells when its arguments come from others | `Part.module_on` |
| Run the function's code twice in `Fn.operands` or in a copy of `Fn.invoke` | `Fn.apply_operands`, `Fn.run_invoke` |
| Run the constructor twice or drop the methods in `Contract.part` | `Contract.run_part`, `Contract.part_module` |
| Skip the test for code in the initializer | `Initializable.initialized`, `Kept.init_frame` |
| Drop the part's cells behind a proxy | `Initializable.inventory` |
| Accept any two cells under one root in a copy of `Part.Cell.Distinct` | `Initializable.separate` |
| Read zero in place of the stored value in a kept method | `Kept.call` |
| Store nothing in a kept constructor | `Kept.setup` |
| Let a second store consume a write permission that was already used | `Kept.write_effect` |
| Permit any initializer body to write the kept root | `Kept.exclusive` |
| Drop the claim on the stored value or keep no method | `Kept.reserved`, `Kept.inventory` |
| Run `initialize` without the proxy check | `UUPS.launched` |
| Put the part's methods before `initialize` | `UUPS.launches` |
| Validate the authority after the part's constructor | `AccessManaged.setup_managed` |
| Drop the authority's cell from a managed part | `AccessManaged.managed_parts` |
