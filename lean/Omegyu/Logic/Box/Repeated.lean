import Omegyu.Dsl.Box.Repeated
import Omegyu.Logic.Simp

/-!
# Repeated labels

The result of a fold over labelled positions agrees with the source list
in order. An invalid label stops validation before the continuation.
-/

namespace Omegyu.Expr

variable {t : Ty} {c : Context}

private theorem replicated_eval (xs : List (Expr Ty.denote t)) :
    ((replicated xs).eval c).map (Values.ofReplicate (a := t) xs.length) =
      xs.mapM (fun e => e.eval c) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, ← ih, replicated]
    simp only [Expr.eval]
    cases x.eval c <;> cases (replicated xs).eval c <;> rfl

theorem ofList_eval (xs : List (Expr Ty.denote t)) :
    (ofList xs).eval c = xs.mapM (fun e => e.eval c) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [← replicated_eval, ofList, vector, Expr.eval, Expr.eval]
    cases (replicated (x :: xs)).eval c <;> rfl

end Omegyu.Expr

namespace Omegyu.Box.Layer

variable {X A : Type} {t : Ty} {c : Context}

theorem repeated_eval (project : A → Layer (Expr Ty.denote t) X) (xs : List A) (base : Nat) :
    ((repeated project xs).label base).eval c =
      ((traverse project xs).label base).mapM (fun e => e.eval c) :=
  Expr.ofList_eval _

theorem bounds_eval (xs : List X) (base : Nat) :
    ((bounds (V := Ty.denote) xs).label base).eval c =
      .ok (BitVec.ofNat 256 base, BitVec.ofNat 256 (base + xs.length), ()) := rfl

end Omegyu.Box.Layer

namespace Omegyu.Box.Children

variable {ι : Operand} {X : Type} {t ρ σ : Ty} {c : Context} {st : State}
  {xs : Expr Ty.denote (.array t)} {vs : List t.denote}
  {openItem : Expr Ty.denote t → Code Ty.denote ι X}

/-- Indexed traversal of a list agrees with a fallible fold when each
step computes its source result and leaves the ambient state alone. -/
private theorem iterate_list {A B : Type} {vs : List A}
    {step : Nat → B × State → Except Failure (B × State)}
    (f : B → A → Except Failure B)
    (item : ∀ i a v, vs[i]? = some v → step i (a, st) = (f a v).map (·, st))
    (init : B) : iterate step vs.length 0 (init, st) = (vs.foldlM f init).map (·, st) := by
  suffices ∀ (tail : List A) (i : Nat) (a : B), vs.drop i = tail →
      iterate step tail.length i (a, st) = (tail.foldlM f a).map (·, st) from
    this vs 0 init rfl
  intro tail
  induction tail with
  | nil => intros; rfl
  | cons x xs ih =>
    intro i a eq
    have head : vs[i]? = some x := by rw [← List.head?_drop, eq]; rfl
    have more : vs.drop (i + 1) = xs := by rw [← List.drop_drop, eq]; rfl
    rw [List.length_cons, iterate, item i a x head, List.foldlM_cons]
    cases f a x with
    | error => rfl
    | ok b => exact ih (i + 1) b more

theorem labels_at_run (input : xs.eval c = .ok vs) (fits : vs.length < 2 ^ 256)
    {index : Expr Ty.denote .u256} {j : U256} (idx : index.eval c = .ok j)
    (k : X → Stmt Ty.denote ι ρ) :
    ((labels xs openItem).at index ρ k).run c st =
      if h : j.toNat < vs.length then (openItem (.var vs[j.toNat]) ρ k).run c st
      else .error (.panic 0x32) := by
  simp only [Children.at, labels, evm_simp, input, idx, BitVec.lt_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fits, decide_eq_true_eq]
  by_cases bound : j.toNat < vs.length
  · simp only [bound, dite_true, ite_true, show (0 : U256).toNat = 0 from rfl,
      Nat.zero_add, show j.toNat < 2 ^ 256 from j.isLt, show (0 : U256) + j = j by simp, Except.ok_bind,
      List.getElem?_eq_getElem bound]
  · simp [bound]

theorem labels_fold_run (input : xs.eval c = .ok vs) (fits : vs.length < 2 ^ 256)
    {init : Expr Ty.denote σ} {v : σ.denote} (start : init.eval c = .ok v)
    (body : X → Expr Ty.denote σ → Code Ty.denote ι (Expr Ty.denote σ))
    (f : σ.denote → t.denote → Except Failure σ.denote)
    (step : ∀ x a, ((do body (← openItem (.var x)) (.var a)) :
      Code Ty.denote ι (Expr Ty.denote σ)).toStmt.run c st = (f a x).map (·, st))
    (k : Expr Ty.denote σ → Stmt Ty.denote ι ρ) :
    ((labels xs openItem).fold init body ρ k).run c st =
      (vs.foldlM f v).bind (fun y => (k (.var y)).run c st) := by
  simp only [fold, labels, evm_simp, start, input, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  rw [iterate_list (vs := vs) f]
  · cases vs.foldlM f v <;> rfl
  · intro i a x h
    have small := Nat.lt_trans (List.getElem?_eq_some_iff.mp h).choose fits
    simp only [show (0 : U256).toNat = 0 from rfl, Nat.zero_add,
      show (0 : U256) + BitVec.ofNat 256 i = BitVec.ofNat 256 i by simp, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small, small, ite_true, h, Except.ok_bind]
    exact step x a

private def accept (valid : t.denote → Bool) (_ : Unit) (x : t.denote) : Except Failure Unit :=
  if valid x then .ok () else .error (.panic invalidTag)

private theorem accepted (valid : t.denote → Bool) (ys : List t.denote) :
    ys.foldlM (accept valid) () =
      if ys.all valid then .ok () else .error (.panic invalidTag) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldlM_cons, accept]
    cases h : valid y <;> simp [h, ih, Except.error_bind, Except.ok_bind]

theorem validate_run (input : xs.eval c = .ok vs) (fits : vs.length < 2 ^ 256)
    (check : Expr Ty.denote t → Code Ty.denote ι Unit)
    (valid : t.denote → Bool)
    (test : ∀ v, (check (.var v) .unit (fun _ => .ret (.const ()))).run c st =
      if valid v then .ok ((), st) else .error (.panic invalidTag))
    (k : Unit → Stmt Ty.denote ι ρ) :
    (validate xs check ρ k).run c st =
      if vs.all valid then (k ()).run c st else .error (.panic invalidTag) := by
  simp only [validate, evm_simp, input, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  rw [iterate_list (vs := vs) (accept valid)]
  · rw [accepted]
    split <;> rfl
  · intro i a x h
    have small := Nat.lt_trans (List.getElem?_eq_some_iff.mp h).choose fits
    simp only [Nat.mod_eq_of_lt small, h, Except.ok_bind, test, accept]
    split <;> rfl

end Omegyu.Box.Children
