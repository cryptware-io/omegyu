import Tests.Gas.Loops
import Omegyu.Check.Reduction

/-! A resource certificate on the complete emitted dispatcher for a
single dynamic ABI argument. The body of the array is unrestricted. -/

namespace Tests.Gas.Loops
open Omegyu Evm Evm.Gas
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

run_cmd do
  let .ok image := Compile.compile contract | throwError "could not compile Loops"
  Omegyu.Check.literal `runtime image.runtime
  Omegyu.Check.literal `creation image.creation

def image : Compile.Compiled where
  runtime := runtime
  creation := creation
  nonempty := by decide +kernel
  allowed := by decide +kernel

#guard (Compile.compile contract).toOption.any fun p =>
  p.runtime == image.runtime && p.creation == image.creation

def model := Compile.inspector contract image .interpreted

private def limit : Estimate := { work := 1247, stack := 7, memory := 14 }

private theorem inferred : model.infer 600 (array 10) = some limit := by
  decide +kernel

/-- A sender may pad, truncate or otherwise malform the remaining data.
No success assumption is needed, including on arithmetic overflow. -/
theorem bounded {t : Envelope} {b : Evm.Block} {w : Evm.World} {addr : Address}
    {words : List U256} {r : Receipt t .prague}
    (installed : Compile.Installed contract image addr words w)
    (sent : t.to = some addr) (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact simulate t b w = .ok r)
    (selected : (Resources.Route.method ILoops.total.sig).Selects t.data)
    (head : Stack.load t.data 4 = 32) (length : Stack.load t.data 36 ≤ 10) :
    r.own.gas ≤ 1289 ∧ r.otherGas = 0 ∧ r.own.memory ≤ 14 ∧ r.own.stack ≤ 7 ∧
    (1289 ≤ t.budget .prague → Evm.Fork.failed r.answer.result = false) := by
  have choice : (array 10).Selects t.data :=
    Resources.Route.wordAtMost_iff.mpr ⟨Resources.Route.wordEq_iff.mpr ⟨selected, head⟩, length⟩
  have cov := installed.ensures sent ordinary billed choice (model.covers inferred)
  have limits := cov.holds (limit := ⟨.plusCalls 1289, 14, 7⟩)
    (by simp [Estimate.Fits, Estimate.localGas, limit, Memory.price])
  have cost := Budget.plusCalls.mp limits
  refine ⟨(Bounds.le_iff.mp cost).1, Nat.eq_zero_of_le_zero (cov.calls _ rfl),
    limits.2.1, limits.2.2, ?_⟩
  exact installed.funded sent ordinary billed choice inferred limit.fits_budget

#print axioms bounded

private def axis : Resources.Axis := ⟨0, 36, .count, 3⟩

private def region (n : Nat) : Resources.Cell :=
  (({} : Resources.Cell).add axis n).guard (4, 32)

private def cells := (List.range 4).map region

private def curve : Resources.Curve := ⟨⟨287, [96]⟩, ⟨4, [1]⟩, 7, true⟩

private def inferredFamily := Compile.inferFamily contract image .interpreted ILoops.total.sig
  cells [.count] 600 (b := .one 3) (Resources.Bounds.one 3).blank (.inferred rfl) 0

/-- Reduce the entire inference on the literal image. No unverified
evaluation supplies a proof. -/
private theorem equation : (inferredFamily.toOption.map Subtype.val) = some curve := by
  decide +kernel

theorem schedule (n : Nat) (le : n ≤ 3) : ∃ a,
    model.infer 600 ((region n).route ILoops.total.sig) = some a ∧
    a.Fits ⟨.total (287 + 96 * n + Memory.price (4 + n)), 4 + n, 7⟩ := by
  have ok := equation
  cases h : inferredFamily with
  | error => rw [h] at ok; contradiction
  | ok item =>
    rw [h] at ok
    have eq : item.val = curve := Option.some.inj ok
    have proof := item.property
    rw [eq] at proof
    have mem : region n ∈ cells := List.mem_map_of_mem (List.mem_range.mpr (by omega))
    have inside : Resources.Within ((region n).box 1) [n] := by
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, trivial⟩
    have fits := proof (region n) mem [n] inside
    rw [Resources.Curve.blank] at fits
    simpa [model, Compile.Calls.interpreted, Resources.Curve.estimate, Resources.Line.eval, Resources.Line.terms,
      Resources.Units.index, curve] using fits

#print axioms schedule

end Tests.Gas.Loops
