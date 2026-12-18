import Omegyu.Compile.Resources.Certify

/-!
# Selecting input-dependent resource rules

A measure reads one calldata word under explicit ABI head constraints.
Counts include numeric loop limits, array elements and recursive nodes.
Bytes and strings use the number of occupied 32-byte payload words.
The maximum always applies to the raw count, including a partial word.
-/

namespace Omegyu.Resources

open Evm.Gas

inductive Units where
  | count
  | words
  deriving Repr, DecidableEq

def Units.index : Units → Nat → Nat
  | .count, n => n
  | .words, n => Evm.Gas.words n

def Units.low : Units → Nat → Nat
  | .count, i => i
  | .words, i => 32 * i - 31

def Units.high : Units → Nat → Nat
  | .count, i => i
  | .words, i => 32 * i

theorem Units.range (u : Units) (n : Nat) :
    u.low (u.index n) ≤ n ∧ n ≤ u.high (u.index n) := by
  cases u <;> simp only [low, high, index, Evm.Gas.words] <;> omega

theorem Units.monotone (u : Units) {x y : Nat} (le : x ≤ y) :
    u.index x ≤ u.index y := by
  cases u <;> simp only [index, Evm.Gas.words] <;> omega

structure Measure where
  offset : U256
  units : Units := .count
  pointers : List (U256 × U256) := []
  deriving Repr, DecidableEq

inductive Parameter where
  | auto
  | argument (index : Nat)
  | explicit (measure : Measure)
  deriving Repr

private def positions (types : List Ty) (accept : Ty → Bool) : List Nat :=
  types.zipIdx.filterMap fun (ty, i) => if accept ty then some i else none

private def locate (sig : Sig) (i : Nat) : Except String Measure := do
  let some ty := sig.params[i]? | throw "Size parameter outside the signature."
  let prior := sig.params.take i
  let pos := 4 + 32 * Values.headSize prior
  let tail := 32 * Values.headSize sig.params
  unless pos < 2^256 && 4 + tail < 2^256 do throw "ABI head exceeds one address word."
  let head := BitVec.ofNat 256 pos
  if ty matches .uint _ then return { offset := head }
  if prior.any Ty.dynamic then throw "A later ABI tail depends on earlier lengths. Use .args to bound them together."
  let units ← match ty with
    | .array _ => pure Units.count
    | .bytes | .string => pure Units.words
    | _ => throw "Choose an unsigned count, array, bytes, string or an explicit word."
  return {
    offset := BitVec.ofNat 256 (4 + tail), units,
    pointers := [(head, BitVec.ofNat 256 tail)] }

/-- Infer the ABI position of a scalar or the first dynamic tail. For
later dynamic tails, the offset depends on earlier values. An explicit
measure can constrain all the pointers it relies on. -/
def Parameter.resolve (sig : Sig) : Parameter → Except String Measure
  | .explicit m => .ok m
  | .auto => do
    let candidates := match positions sig.params Ty.dynamic with
      | [] => positions sig.params (· matches .uint _)
      | xs => xs
    let [i] := candidates | throw "Use .args for multiple inputs or .argument to select one."
    locate sig i
  | .argument i => locate sig i

def Route.decideSelects (data : ByteArray) : (r : Route) → Decidable (r.Selects data)
  | .method _ | .receive | .short _ | .unknown _ => by rw [Route.Selects]; infer_instance
  | .within r w => by
    letI := r.decideSelects data
    rw [Route.Selects, Stack.Window.Accepts]
    infer_instance

namespace Measure

/-- The calldata observation is a word of the canonical ABI encoding.
This relation is computational even when the argument values are variables. -/
def WordAt (ws : List U256) (off x : U256) : Prop :=
  let i := (off.toNat - 4) / 32
  off.toNat = 4 + 32 * i ∧ ws[i]? = some x

theorem WordAt.load {ws : List U256} {off x : U256} (h : WordAt ws off x) (sig : Sig) :
    Stack.load (Request.method sig ws).data off = x := by
  let i := (off.toNat - 4) / 32
  obtain ⟨pos, entry⟩ := h
  have index : i < ws.length := List.getElem?_eq_some_iff.mp entry |>.choose
  have size : (Request.method sig ws).data.size = 4 + 32 * ws.length := by
    rw [Request.data, ByteArray.size_append, size_selectorBytes, size_wordBytes]
  have before : off.toNat < (Request.method sig ws).data.size := by
    change off.toNat = 4 + 32 * i at pos
    omega
  have actual := bytesWords_append (selectorBytes sig.name sig.params) ws
  rw [size_selectorBytes] at actual
  have same := congrArg (fun words => words[i]?) actual
  change (bytesWords _ 4 ws.length)[i]? = ws[i]? at same
  rw [bytesWords, List.getElem?_map, List.getElem?_range index, Option.map_some] at same
  rw [Stack.load, ite_eq_right (Nat.not_le.mpr before), Request.data, pos]
  exact Option.some.inj (same.trans entry)

end Measure
end Omegyu.Resources
