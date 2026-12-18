import Omegyu.Compile.Resources.Formula

/-!
# Checking an input-dependent family of bytecode bounds

The analyzer runs once per ABI region. A monotonicity proof covers
the interior for inferred formulas. Arbitrary user functions can
distinguish sizes in the same region, so check those points too.
-/

namespace Omegyu

open Evm.Gas

namespace Resources

def includes : List Span → List Nat → Bool
  | [], [] => true
  | s :: ss, n :: ns => s.lo ≤ n && n ≤ s.hi && includes ss ns
  | _, _ => false

theorem includes_iff {ss : List Span} {ns : List Nat} : includes ss ns ↔ Within ss ns := by
  induction ss generalizing ns with
  | nil => cases ns <;> simp [includes, Within]
  | cons s ss ih => cases ns <;> simp [includes, Within, Span.Contains, ih]

/-- Traverse a product lazily and keep the failing input for diagnostics. -/
def failure : List Span → (List Nat → Bool) → Option (List Nat)
  | [], ok => if ok [] then none else some []
  | s :: ss, ok => s.values.findSome? fun n =>
    (failure ss (fun ns => ok (n :: ns))).map (n :: ·)

theorem passed {ss : List Span} {ok : List Nat → Bool} (done : failure ss ok = none)
    {ns : List Nat} (h : Within ss ns) : ok ns := by
  induction ss generalizing ns ok with
  | nil =>
    cases ns with
    | nil => simpa [failure] using done
    | cons => contradiction
  | cons s ss ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      apply ih (ok := fun ns => ok (n :: ns)) _ h.2
      rw [failure, List.findSome?_eq_none_iff] at done
      simpa using done n (Span.mem h.1)

def display : List Nat → String
  | [n] => toString n
  | ns => toString ns

end Resources

namespace Compile

open Resources

/-- Every point in every region must have an inspection whose gas and
space estimates fit the declared formula. -/
def Family (c : Contract) (p : Compiled) (calls : Calls) (sig : Sig) (cells : List Cell)
    (arity fuel : Nat) (budget : List Nat → Budget) : Prop :=
  ∀ cell ∈ cells, ∀ ns, Within (cell.box arity) ns → ∃ a,
    (inspector c p calls.replies).infer fuel (cell.route sig) = some a ∧ a.Fits (budget ns)

structure Samples {α : Type} (infer : Cell → Option α) (cells : List Cell) where
  items : List (Cell × α)
  complete : items.map Prod.fst = cells
  found : ∀ x ∈ items, infer x.1 = some x.2

def Samples.collect {α : Type} (infer : Cell → Option α) (label : String) (arity : Nat) :
    (cells : List Cell) → Except String (Samples infer cells)
  | [] => .ok ⟨[], rfl, by simp⟩
  | cell :: rest => do
    match h : infer cell with
    | none =>
      let point := (cell.box arity).map Span.lo
      throw s!"{label} at size {display point} is inconclusive. Check input bounds and analysis depth."
    | some a =>
      let tail ← collect infer label arity rest
      return ⟨(cell, a) :: tail.items, by simp [tail.complete], by
        intro x used
        rcases List.mem_cons.mp used with rfl | later
        · exact h
        · exact tail.found x later⟩

variable {b : Resources.Bounds} {scale : b.Scaling}

private def violation (curve : Curve) (units : List Units) (check : Check scale)
    (ss : List Span) (a : Estimate) : Option (List Nat) :=
  match check with
  | .inferred _ =>
    let corner := ss.map Span.lo
    if a.permits (curve.estimate units corner) then none else some corner
  | .custom => failure ss (fun ns => a.permits (curve.budget scale units ns))

private theorem covers_box {a : Estimate} {ss : List Span} {curve : Curve}
    {units : List Units} {check : Check scale} (ok : violation curve units check ss a = none)
    {ns : List Nat} (h : Within ss ns) : a.Fits (curve.budget scale units ns) := by
  cases check with
  | inferred empty =>
    rw [empty, Curve.blank]
    apply curve.lower units h
    apply Estimate.permits_iff.mp
    simpa [violation] using ok
  | custom => exact Estimate.permits_iff.mp (passed ok h)

private def volume (ss : List Span) : Nat :=
  ss.foldl (fun n s => n * (s.hi + 1 - s.lo)) 1

def checkPoints (label : String) (cells : List Cell) (arity points : Nat) :
    Except String Unit := do
  let size := cells.foldl (fun n cell => n + volume (cell.box arity)) 0
  if size > points then
    throw s!"{label} needs {size} formula checks. Increase points ({points}) or reduce the maxima."

def inferFamily (c : Contract) (p : Compiled) (calls : Calls) (sig : Sig)
    (cells : List Cell) (units : List Units) (fuel : Nat) (scale : b.Scaling)
    (check : Check scale) (points : Nat) :
    Except String {curve : Curve // Family c p calls sig cells b.arity fuel
      (curve.budget scale units)} := do
  let label := Inspector.routeName (.method sig)
  if check matches .custom then
    checkPoints label cells b.arity points
  let model := inspector c p calls.replies
  let table ← Samples.collect (fun cell => model.infer fuel (cell.route sig)) label b.arity cells
  let curve := Curve.fit b.arity (table.items.map fun (cell, a) =>
    (units.zipWith (fun u s => u.index s.lo) (cell.box b.arity), a))
  let reject (item : Cell × Estimate) :=
    (violation curve units check (item.1.box b.arity) item.2).map (item, ·)
  match h : table.items.findSome? reject with
  | some ((cell, a), ns) =>
    let issue := Inspector.Issue.inconclusive ⟨cell.route sig, curve.budget scale units ns⟩ a
    throw s!"At size {display ns}, {issue.message}"
  | none =>
    return ⟨curve, by
      intro cell mem ns inside
      rw [← table.complete] at mem
      obtain ⟨⟨key, a⟩, used, eq⟩ := List.mem_map.mp mem
      change key = cell at eq
      subst key
      refine ⟨a, table.found _ used, covers_box (check := check) ?_ inside⟩
      simpa [reject] using List.findSome?_eq_none_iff.mp h _ used⟩

end Compile
end Omegyu
