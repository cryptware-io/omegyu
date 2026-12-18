import Omegyu.Compile.Resources.Analysis
import Omegyu.Evm.Resource.Stack.Replay

/-!
# Local admission, branches and conservative instruction costs

These small arithmetic checks are independent of the choice of abstract
state. A warm slot is possible throughout, but the ceiling must also
cover a transaction that has never visited it.
-/

namespace Tests.Gas.Analysis

open Omegyu Evm Evm.Gas Prague.Upper

private def send : Estimate :=
  estimate .call 7 fun i => if i = 0 then 17_700 else if i = 2 then 1 else 0

example : send.work = 36600 ∧ send.calls = some 20_000 := by decide +kernel

example : (estimate .sstore 2 (fun _ => 0)).work = 22100 := by decide +kernel

example : (estimate .mcopy 3 (fun i => [0, 512, 33][i]?.getD 0)).memory = 18 := by
  decide +kernel

example : (estimate .mcopy 3 (fun i => if i = 2 then 0 else 2^256 - 1)).memory = 0 := by
  decide +kernel

private def twice : Estimate :=
  let write := estimate .mstore 2 (fun _ => 32)
  write.seq write

example : twice.localGas = 12 ∧ twice.memory = 2 ∧ twice.stack = 2 := by decide +kernel

example : (twice.join send).totalGas = some 56606 := by decide +kernel

example : send.permits { gas := .plusCalls 36600, memory := 0 } ∧
    !send.permits { gas := .total 56599, memory := 0 } ∧
    send.permits { gas := .total 56600, memory := 0 } := by decide +kernel

example : Analysis.branches (fun x : Bool => if x then some send else none) [true, false] =
    none := by decide +kernel

private def infer (bytes : Array UInt8) : Option Estimate :=
  (Stack.analysis (Stack.image ⟨bytes⟩) .interpreted).solve 16 { input := {} }

/-- A cold read followed by a stop. -/
example : infer #[0x5f, 0x54, 0] = some ⟨2102, 1, 0, some 0, false⟩ := by decide +kernel

/-- The same unknown key stays warm through DUP and SWAP. A second
independent computation is conservatively charged as a cold access. -/
example : (infer #[0x34,0x80,0x54,0x90,0x55,0]).map Estimate.work =
    some (2 + 3 + 2100 + 3 + 2301) := by decide +kernel
example : (infer #[0x34,0x54,0x33,0x55,0]).map Estimate.work =
    some (2 + 2100 + 2 + 22100) := by decide +kernel

/-- Clean set, possible clean reset, repeated value, and clear. A cheap
write still has to pass the 2300 gas sentry. -/
example : (infer #[0x60,1,0x5f,0x55,0x60,2,0x5f,0x55,0x60,2,0x5f,0x55,0x5f,0x5f,0x55,0]).map
    Estimate.work = some (5 + 22100 + 5 + 2900 + 5 + 2301 + 4 + 2900) := by decide +kernel

/-- An account and a storage key with the same bits have distinct warmth. -/
example : (infer #[0x5f,0x31,0x5f,0x3b,0x5f,0x54,0x5f,0x54,0]).map Estimate.work =
    some (2 + 2600 + 2 + 100 + 2 + 2100 + 2 + 100) := by decide +kernel

/-- The external call boundary invalidates current values and journal
assumptions. Even a successful reply need not preserve a stored value. -/
example : (infer #[0x60,1,0x5f,0x55,0x5f,0x5f,0x5f,0x5f,0x5f,0x5f,0xfa,0x60,1,0x5f,0x55,0]).map
    Estimate.work = some (5 + 22100 + 12 + 5200 + 5 + 22100) := by decide +kernel

/-- A literal false conditional can skip an invalid target. -/
example : infer #[0x5f, 0x5f, 0x57, 0] = some ⟨14, 2, 0, some 0, false⟩ := by decide +kernel

example : infer #[0x34, 0x5f, 0x57, 0] = none := by decide +kernel
example : infer #[0x5b, 0x5f, 0x56] = none := by decide +kernel
example : infer #[0x5f, 0x01, 0] = none := by decide +kernel
example : infer #[0x60, 1, 0x5f, 0x5f, 0x3e, 0] = none := by decide +kernel
example : infer #[0x61, 1] = none := by decide +kernel
example : Stack.copyable (.const 0) (Stack.Value.reply 99).expire = false := rfl

private def checked (bytes : Array UInt8) : Option Estimate :=
  (Stack.checked (Stack.image ⟨bytes⟩) .interpreted).solve 16 { input := {} }

/-- GAS is safe to erase before a call. An ignored immediate is never
an instruction. A zero-gas invocation still needs child agreement. -/
example : (checked #[0x5f,0x5f,0x5f,0x5f,0x5f,0x5a,0xfa,0]).any Estimate.invokes := by
  decide +kernel
example : (checked #[0x5f,0x5f,0x5f,0x5f,0x5f,0x5f,0xfa,0]).map
    (fun a => (a.invokes, a.calls)) = some (true, some 0) := by decide +kernel
example : (checked #[0x60,0x5a,0]).map Estimate.invokes = some false := by decide +kernel

/-- Price-only analysis can allow code that inspects GAS directly.
The semantic check refuses to identify the two readings. -/
example : (infer #[0x5a,0x5f,0x52,0]).isSome ∧
    checked #[0x5a,0x5f,0x52,0] = none := by decide +kernel

private def exits (bytes : Array UInt8) (e : Ending) : Option (Option Nat) :=
  ((Stack.checked (Stack.image ⟨bytes⟩) .interpreted).outcomes 16 { input := {} }).map
    fun report => (report e).bind Estimate.totalGas

/-- Both paths pay for the test. Only one can execute SLOAD. -/
private def forked := #[0x34, 0x60, 8, 0x57, 0x5f, 0x54, 0x50, 0, 0x5b, 0x5f, 0x5f, 0xfd].map UInt8.ofNat

example : exits forked .returned = some (some 2119) ∧
    exits forked .reverted = some (some 20) := by decide +kernel
example : exits #[0] .reverted = some none := by decide +kernel
example : exits #[0x5f,0x5f,0xfd] .returned = some none := by decide +kernel
example : exits #[0x56] .returned = none := by decide +kernel

end Tests.Gas.Analysis
