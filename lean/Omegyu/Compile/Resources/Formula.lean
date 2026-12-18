import Omegyu.Compile.Resources.Dimensions

/-!
# Resource formulas with one argument per measured coordinate

The number of arguments is fixed by the declaration. The verifier
proposes nonnegative affine bounds in element counts and payload words.
It prices memory expansion separately, retaining the quadratic term.
-/

namespace Omegyu.Resources

open Evm.Gas

abbrev Arguments (α : Type) : Nat → Type
  | 0 => α
  | n + 1 => Nat → Arguments α n

namespace Arguments

def apply : (n : Nat) → Arguments α n → List Nat → α
  | 0, result, _ => result
  | n + 1, f, xs => apply n (f (xs.headD 0)) xs.tail

def curry : (n : Nat) → (List Nat → α) → Arguments α n
  | 0, f => f []
  | n + 1, f => fun x => curry n (fun xs => f (x :: xs))

def const (x : α) : (n : Nat) → Arguments α n
  | 0 => x
  | n + 1 => fun _ => const x n

theorem apply_const (x : α) (n : Nat) (ns : List Nat) : apply n (const x n) ns = x := by
  induction n generalizing ns with
  | zero => rfl
  | succ n ih => exact ih _

theorem apply_curry (f : List Nat → α) {n : Nat} {xs : List Nat} (len : xs.length = n) :
    apply n (curry n f) xs = f xs := by
  subst n
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (fun tail => f (x :: tail))

end Arguments

abbrev Bounds.Scaling (b : Bounds) := Arguments Limits b.arity

def Bounds.Scaling.linear (base slope : Nat) : Nat → Limits :=
  fun n => .total (base + slope * n)

def Bounds.Scaling.plusCalls (base slope : Nat) : Nat → Limits :=
  fun n => .plusCalls (base + slope * n)

def Bounds.blank (b : Bounds) : b.Scaling := Arguments.const {} b.arity

def Bounds.limits (b : Bounds) (f : b.Scaling) := Arguments.apply b.arity f

/-- The fast check needs evidence that every limit is inferred. -/
inductive Check {b : Bounds} (scale : b.Scaling) where
  | inferred (empty : scale = b.blank)
  | custom

structure Line where
  base : Nat
  slopes : List Nat
  deriving Repr, DecidableEq

def Line.terms : List Nat → List Units → List Nat → Nat
  | k :: ks, u :: us, x :: xs => k * u.index x + Line.terms ks us xs
  | _, _, _ => 0

def Line.eval (l : Line) (us : List Units) (ns : List Nat) :=
  l.base + Line.terms l.slopes us ns

private theorem le_terms {ss : List Span} {ns : List Nat} (inside : Within ss ns)
    (ks : List Nat) (us : List Units) :
    Line.terms ks us (ss.map Span.lo) ≤ Line.terms ks us ns := by
  induction ss generalizing ns ks us with
  | nil => cases ns <;> simp_all [Within]
  | cons s ss ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      obtain ⟨h, tail⟩ := inside
      cases ks with
      | nil => exact Nat.le_refl _
      | cons k ks =>
        cases us with
        | nil => exact Nat.le_refl _
        | cons u us =>
          exact Nat.add_le_add (Nat.mul_le_mul_left k (u.monotone h.1)) (ih tail ks us)

theorem Line.lower (l : Line) (us : List Units) {ss : List Span} {ns : List Nat}
    (h : Within ss ns) : l.eval us (ss.map Span.lo) ≤ l.eval us ns :=
  Nat.add_le_add_left (le_terms h ..) _

structure Curve where
  work : Line
  memory : Line
  stack : Nat
  total : Bool
  deriving Repr, DecidableEq

variable {b : Bounds} {a : Estimate}

def Curve.estimate (curve : Curve) (us : List Units) (ns : List Nat) : Budget :=
  let memory := curve.memory.eval us ns
  let gas := curve.work.eval us ns + Memory.price memory
  ⟨if curve.total then .total gas else .plusCalls gas, memory, curve.stack⟩

def Curve.budget (curve : Curve) (scale : b.Scaling) (us : List Units) (ns : List Nat) : Budget :=
  (b.limits scale ns).fill (curve.estimate us ns)

theorem Curve.honored (curve : Curve) (scale : b.Scaling) (us : List Units) (ns : List Nat) :
    (b.limits scale ns).Matches (curve.budget scale us ns) :=
  Limits.matches_fill ..

theorem Curve.lower (curve : Curve) (us : List Units) {ss : List Span} {ns : List Nat}
    (h : Within ss ns) (ok : a.Fits (curve.estimate us (ss.map Span.lo))) :
    a.Fits (curve.estimate us ns) := by
  have height := curve.memory.lower us h
  have gas := Nat.add_le_add (curve.work.lower us h) (Memory.monotone height)
  refine ⟨ok.1, Nat.le_trans ok.2.1 height, ?_⟩
  have bound := ok.2.2
  cases total : curve.total <;> simp only [estimate, total, Bool.false_eq_true, ↓reduceIte] at bound ⊢
  · exact Nat.le_trans bound gas
  · obtain ⟨k, eq, le⟩ := bound
    exact ⟨k, eq, Nat.le_trans le gas⟩

theorem Curve.blank (curve : Curve) (b : Bounds) (us : List Units) (ns : List Nat) :
    curve.budget b.blank us ns = curve.estimate us ns := by
  rw [budget, Bounds.limits, Bounds.blank, Arguments.apply_const]
  rfl

/-- Estimate each slope from the most distant pair on its axis. This
keeps one-time loop entry costs in the base. Raise the intercept
to cover any additional work at mixed points. Verification is independent
of both choices. -/
def Line.fit {α : Type} (arity : Nat) (items : List (List Nat × α))
    (cost : α → Nat) : Line :=
  let origin := (items.head?.map Prod.fst).getD []
  let base := (items.head?.map fun x => cost x.2).getD 0
  let slopes := (List.range arity).map fun i =>
    let start := origin[i]?.getD 0
    let (_, slope) := items.foldl (fun (width, slope) (point, a) =>
      let delta := point[i]?.getD 0 - start
      if delta ≤ width || point.set i start != origin then (width, slope)
      else (delta, (cost a - base) / delta)) (0, 0)
    slope
  let adjust := items.foldl (fun acc (point, a) =>
    max acc (cost a - (slopes.zipWith (· * ·) point).sum)) 0
  ⟨adjust, slopes⟩

def Curve.fit (arity : Nat) (items : List (List Nat × Estimate)) : Curve :=
  let total := items.all fun (_, a) => (Compile.callBudget a).gas matches .total _
  let work := Line.fit arity items fun a => a.work + if total then a.calls.getD 0 else 0
  ⟨work, Line.fit arity items Estimate.memory, items.foldl (fun s x => max s x.2.stack) 0, total⟩

def Line.render (l : Line) (names : List String) : String :=
  let terms := l.slopes.zipWith (fun k name => match k with
    | 0 => ""
    | 1 => " + " ++ name
    | _ => s!" + {k} * {name}") names
  toString l.base ++ String.join terms

private def labels (sig : Sig) (maximum : Resources.Bounds) : List String :=
  match maximum with
  | .one _ => [""]
  | .args bs =>
    let fields := bs.zipIdx.flatMap fun (b, i) =>
      let name := sig.names[i]?.getD ""
      let stem := if !name.isEmpty && name.toList.all Char.isAlphanum &&
          name.toList.head?.any Char.isAlpha then name else s!"arg{i+1}"
      (List.range b.arity).map fun j => if b.arity = 1 then stem else stem ++ toString (j+1)
    if fields.Nodup then fields else fields.zipIdx.map fun (_, i) => s!"arg{i+1}"

def arguments (sig : Sig) (maximum : Resources.Bounds) (units : List Units)
    (lines : List Line) : String × List String :=
  let args := (units.zip (labels sig maximum)).zipIdx.map fun ((u, stem), i) =>
    let label (unit : String) := if stem.isEmpty || stem = unit then unit else stem ++ unit.capitalize
    let n := if stem.isEmpty then "n" else label (if u == .words then "words" else "count")
    let bytes := label "bytes"
    if lines.all (fun line => line.slopes[i]? == some 0) then ("_", n, "")
    else match u with
      | .count => (n, n, "")
      | .words => (bytes, n, s!"\n  let {n} := Omegyu.Evm.Gas.words {bytes}")
  let names := args.map (·.2.1)
  let start := "fun " ++ String.intercalate " " (args.map Prod.fst) ++ " =>" ++
    String.join (args.map (·.2.2))
  (start, names)

end Omegyu.Resources
