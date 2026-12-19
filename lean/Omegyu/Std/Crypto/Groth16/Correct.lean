import Omegyu.Std.Crypto.Groth16.Basic
import Omegyu.Std.Crypto.Precompile.CurveLaw

/-!
# The Groth16 equation

The model uses two independent pairing products. A curve implementation
must justify its encoding, arithmetic and single product-is-one check
before the common verifier law applies. Neither the trusted setup nor the
circuit's meaning follows from a pairing comparison.

Reading gamma in place of beta broke both key laws. Pairing the
linear combination with delta broke `verify_eq`. Accepting the scalar order
broke `reject_alias`. Shifting a vector index broke the input proofs.
-/

namespace Omegyu.Std.Groth16

open Precompile

/-- Partial operations leave malformed points outside the success law. -/
structure Arithmetic (curve : Curve) (GT : Type) where
  linear : curve.Base → List (curve.Base × U256) → Option curve.Base
  inverse : curve.Base → Option curve.Base
  product : List (curve.Base × curve.Twist) → Option GT

variable {ι : Operand} {curve : Curve} {GT : Type} [DecidableEq GT] {n : Nat}
  {ops : Arithmetic curve GT} {c : Context} {s : State}

/-- Compare e(A, B) with e(α, β) · e(IC₀ + ∑ xᵢ ICᵢ, γ) · e(C, δ). -/
def equation (ops : Arithmetic curve GT) (key : Key curve n) (p : Proof curve)
    (xs : Vector U256 n) : Option Bool := do
  guard (curve.admissible p.a ∧ ∀ i : Fin n, xs[i] < curve.order)
  let input ← ops.linear key.offset (key.coefficients.toList.zip xs.toList)
  let left ← ops.product [(p.a, p.b)]
  let right ← ops.product [(key.alpha, key.beta), (input, key.gamma), (p.c, key.delta)]
  return decide (left = right)

abbrev Reads (c : Context) {A : Type} {t : Ty} [Value A t]
    (x : Expr Ty.denote t) (a : A) : Prop := x.eval c = .ok (toVal a)

def ReadsPair (c : Context) {A B : Type} {t u : Ty} [Value A t] [Value B u]
    (x : Expr Ty.denote t × Expr Ty.denote u) (a : A × B) : Prop :=
  Reads c x.1 a.1 ∧ Reads c x.2 a.2

inductive ReadsPairs (c : Context) {A B : Type} {t u : Ty} [Value A t] [Value B u] :
    List (Expr Ty.denote t × Expr Ty.denote u) → List (A × B) → Prop where
  | nil : ReadsPairs c [] []
  | cons {x a xs as} (head : ReadsPair c x a) (tail : ReadsPairs c xs as) :
      ReadsPairs c (x :: xs) (a :: as)

theorem ReadsPairs.length {A B : Type} {t u : Ty} [Value A t] [Value B u]
    {xs : List (Expr Ty.denote t × Expr Ty.denote u)} {as : List (A × B)} (h : ReadsPairs c xs as) :
    xs.length = as.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- Laws for each primitive. The curve modules derive them from the native
calls and their actual argument bytes. -/
structure Correct (ops : Arithmetic curve GT) (c : Context) (s : State) : Prop where
  validate : ∀ {ι : Operand} {a x}, curve.admissible a → Reads c x a →
    Returns c s (curve.validate (ι := ι) x) (fun _ => True)
  linear : ∀ {ι : Operand} {a x xs ts sum}, Reads c x a → ReadsPairs c xs ts →
    ops.linear a ts = some sum →
    Returns c s (curve.linear (ι := ι) x xs) (fun v => Reads c v sum)
  inverse : ∀ {ι : Operand} {a b x left}, curve.admissible a → Reads c x a →
    ops.product [(a, b)] = some left →
    ∃ neg, ops.inverse a = some neg ∧
      Returns c s (curve.negate (ι := ι) x) (fun y => Reads c y neg)
  pairing : ∀ {ι : Operand} {a b neg ps left right xs} (ne : xs ≠ []),
    ops.inverse a = some neg → ops.product [(a, b)] = some left →
    ops.product ps = some right → ReadsPairs c xs ((neg, b) :: ps) →
    (curve.pairing (ι := ι) xs ne).toStmt.run c s = .ok (decide (left = right), s)

private theorem word (x : U256) : toVal x = x := rfl

private theorem signal_ok (order : U256) {κ : Type} (f : κ → Expr Ty.denote .u256) (x : κ → U256)
    (eval : ∀ i, (f i).eval c = .ok (x i)) (small : ∀ i, x i < order) (is : List κ) :
    Returns c s (checkSignals (ι := ι) order (is.map f)) (fun _ => True) := by
  induction is with
  | nil => exact Returns.pure trivial
  | cons i is ih =>
    rw [List.map_cons, checkSignals]
    refine Returns.bind (post := fun _ => True) ?_ fun _ _ => ih
    intro ρ k
    refine ⟨(), trivial, ?_⟩
    simp [evm_simp, eval, small, word]

/-- Reject an alias before evaluating the continuation. -/
theorem reject_alias (order : U256) {x : Expr Ty.denote .u256} {v : U256} (eval : x.eval c = .ok v)
    (large : ¬v < order) (rest : List (Expr Ty.denote .u256)) (ρ : Ty)
    (k : Unit → Stmt Ty.denote ι ρ) :
    (checkSignals order (x :: rest) ρ k).run c s = .error (.error Error.InvalidSignal.decl []) := by
  rw [checkSignals]
  simp [evm_simp, eval, large, word]

private theorem atIndex {α : Type} {τ : Ty} [Value α τ] [NeZero n] (width : n ≤ 2^256)
    {a : Vector α n} {v : Expr Ty.denote (Ty.of (Vector α n))}
    (h : v.eval c = .ok (toVal a)) (i : Fin n) :
    (Expr.index (τ := τ) (p := Nat.pos_of_neZero n) v
      (.const (BitVec.ofNat 256 i.val))).eval c = .ok (toVal a[i]) := by
  have hi := Nat.lt_of_lt_of_le i.isLt width
  change v.eval c = .ok ⟨a.toList.map toVal, by simp⟩ at h
  have idx : (BitVec.ofNat 256 i.val).toNat = i.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  simp [evm_simp, Expr.index, h, idx]

structure ReadsKey (c : Context) (k : KeyFields curve n Ty.denote) (key : Key curve n) : Prop where
  alpha : Reads c k.alpha key.alpha
  beta : Reads c k.beta key.beta
  gamma : Reads c k.gamma key.gamma
  delta : Reads c k.delta key.delta
  offset : Reads c k.offset key.offset
  coefficients : ∀ i : Fin n, Reads c k.coefficients[i] key.coefficients[i]

private theorem scalars [NeZero n] (width : n ≤ 2^256) (xs : Vector U256 n) :
    ∀ i : Fin n, (signals (n := n) (.var (toVal xs)))[i].eval c = .ok xs[i] := by
  intro i
  simp only [signals, Fin.getElem_fin, Vector.getElem_ofFn]
  exact atIndex width (a := xs) (v := .var (toVal xs)) rfl i

private theorem terms_ok {k : KeyFields curve n Ty.denote} {key : Key curve n}
    (keyRead : ReadsKey c k key) {ys : Vector (Expr Ty.denote .u256) n} {xs : Vector U256 n}
    (values : ∀ i : Fin n, ys[i].eval c = .ok xs[i]) :
    ReadsPairs c (List.ofFn fun i : Fin n => (k.coefficients[i], ys[i]))
      (key.coefficients.toList.zip xs.toList) := by
  have zipped : key.coefficients.toList.zip xs.toList =
      List.ofFn (fun i : Fin n => (key.coefficients[i], xs[i])) := by
    apply List.ext_getElem <;> simp
  have go (is : List (Fin n)) : ReadsPairs c
      (is.map fun i => (k.coefficients[i], ys[i]))
      (is.map fun i => (key.coefficients[i], xs[i])) := by
    induction is with
    | nil => exact .nil
    | cons i _ ih => exact .cons ⟨keyRead.coefficients i, values i⟩ ih
  rw [zipped]
  simpa only [List.map_ofFn, Function.comp_id] using go (List.ofFn id)

/-- A successful curve computation returns the comparison of the two
pairing products and preserves the caller's state. -/
theorem verify_eq (ok : Correct ops c s) {k : KeyFields curve n Ty.denote}
    {key : Key curve n} (read : ReadsKey c k key) (p : Proof curve)
    (ys : Vector (Expr Ty.denote .u256) n) (xs : Vector U256 n)
    (values : ∀ i : Fin n, ys[i].eval c = .ok xs[i]) {yes : Bool}
    (computed : equation ops key p xs = some yes) :
    (verify (ι := ι) curve k (.var (toVal p)) ys).toStmt.run c s = .ok (yes, s) := by
  unfold equation at computed
  by_cases valid : curve.admissible p.a ∧ ∀ i : Fin n, xs[i] < curve.order
  · rw [guard, ite_eq_left valid, pure_bind] at computed
    obtain ⟨input, sum, rest⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨left, l, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨right, r, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    let q : Proof.Expr curve Ty.denote := .var (toVal p)
    have a : Reads c q.a p.a := rfl
    obtain ⟨neg, minus, invert⟩ := ok.inverse valid.1 a l
    have checked := signal_ok (ι := ι) curve.order (s := s) (fun i => ys[i]) (fun i => xs[i])
      values valid.2 (List.ofFn id)
    simp only [List.map_ofFn, Function.comp_id] at checked
    rw [show (List.ofFn fun i : Fin n => ys[i]) = ys.toList by
      apply List.ext_getElem <;> simp] at checked
    unfold verify Code.toStmt
    simp only [Code.bind_apply]
    apply Returns.run (ok.validate valid.1 a)
    intro _ _
    apply Returns.run checked
    intro _ _
    apply Returns.run (ok.linear read.offset (terms_ok read values) sum)
    intro x hx
    apply Returns.run invert
    intro y hy
    exact ok.pairing (xs := pairs curve k q x y) (by simp [pairs]) minus l r
      (.cons ⟨hy, rfl⟩ (.cons ⟨read.alpha, read.beta⟩
        (.cons ⟨hx, read.gamma⟩ (.cons ⟨rfl, read.delta⟩ .nil))))
  · simp only [guard, ite_eq_right valid] at computed
    cases computed

/-- The immutable key and the ABI input vector use the same index order. -/
theorem verifier_eq [NeZero n] (width : n ≤ 2^256) (ok : Correct ops c s)
    (key : Key curve n) (p : Proof curve) (xs : Vector U256 n) {yes : Bool}
    (computed : equation ops key p xs = some yes) :
    (verifier (ι := ι) curve (n := n) (.var (toVal key)) (.var (toVal p))
      (.var (toVal xs))).toStmt.run c s = .ok (yes, s) := by
  apply verify_eq ok _ p _ xs (scalars width xs) computed
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun i => ?_⟩
  simp only [supplied, Fin.getElem_fin, Vector.getElem_ofFn]
  apply atIndex width (a := key.coefficients)
  rfl

/-- The same equation holds for a trusted key embedded at compilation. -/
theorem fixed_eq [NeZero n] (width : n ≤ 2^256) (ok : Correct ops c s)
    (key : Key curve n) (p : Proof curve) (xs : Vector U256 n) {yes : Bool}
    (computed : equation ops key p xs = some yes) :
    (fixed (ι := ι) curve key (.var (toVal p)) (.var (toVal xs))).toStmt.run c s =
      .ok (yes, s) := by
  apply verify_eq ok _ p _ xs (scalars width xs) computed
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun i => ?_⟩
  simp only [embedded, Fin.getElem_fin, Vector.getElem_ofFn]
  rfl

end Omegyu.Std.Groth16
