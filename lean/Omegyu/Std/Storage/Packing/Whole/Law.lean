import Omegyu.Std.Storage.Packing.Layout.Size
import Omegyu.Std.Storage.Packing.Indexed.Law
import Omegyu.Logic.Storable

/-!
# Whole storage values

The default instance can keep a native leaf transparent to the DSL.
Its choice agrees with the same space and conversion criteria as the
other layouts. A value under a key uses the very same handle.
-/

namespace Omegyu.Std.Packing

/-- Every positive-width scalar needs a word when stored by itself. -/
private theorem scalar_full {t : Ty} {w : Fin 257} (h : (Request.ofType t) = .scalar w)
    (positive : 0 < w.val) (size : t.size = 1) :
    (layout t).storage.size = t.size := by
  apply Nat.le_antisymm (layout_storage_le t)
  rw [size, Format.storage_size]
  have room := (layout_tight t 0 _).mpr (Nat.le_refl _)
  rw [h, Request.Fits, Request.Within] at room
  obtain ⟨_, _, _, _⟩ := room
  unfold slots
  omega

/-- Both choices attain the same word budget, including any
array heads but excluding the elements beyond each head. -/
theorem stored_size (t : Ty) :
    (stored t).schema.access.storage.span = (layout t).storage.size := by
  have choose (a : Ty) :
      (if improves a then Whole.packed a else ⟨.raw a, fun _ => trivial⟩).schema.access.storage.span =
        (layout a).storage.size := by
    split
    · exact Change.finish_size (layout _) _
    · next keep =>
      apply Nat.le_antisymm _ (layout_storage_le _)
      unfold improves Change.beneficial at keep
      split at keep
      · exact Nat.le_of_not_gt (fun lt => keep (decide_eq_true lt))
      · contradiction
  cases t with
  | uint n =>
    rcases n with ⟨_ | n, h⟩
    · exact choose _
    · exact (scalar_full (t := .uint ⟨n + 1, h⟩) (w := ⟨n + 1, h⟩) rfl (Nat.succ_pos _) rfl).symm
  | int n =>
    rcases n with ⟨_ | n, h⟩
    · exact choose _
    · exact (scalar_full (t := .int ⟨n + 1, h⟩) (w := ⟨n + 1, h⟩) rfl (Nat.succ_pos _) rfl).symm
  | fixed n =>
    rcases n with ⟨_ | n, h⟩
    · exact choose _
    · exact (scalar_full (t := .fixed ⟨n + 1, h⟩) (w := Ty.fixedBits ⟨n + 1, h⟩)
        rfl (by simp) rfl).symm
  | tuple | sum | array | vector => exact choose _
  | wide n =>
    rw [Format.storage_size, layout]
    simp only [Format.direct, id_eq, show slots 0 = 0 from rfl, Nat.zero_add]
    rfl
  | bool | address | bytes | string => rfl

/-- The transparent cases for primitive references agree with the
general decision for every input type. -/
private theorem stored_schema (t : Ty) :
    (stored t).schema = if improves t then representation t else .raw t := by
  have same (a : Ty) (raw : (stored a).schema = .raw a) (h : Change.ofType a = .same) :
      (stored a).schema = if improves a then representation a else .raw a := by
    rw [raw, improves, h, Change.beneficial, ← stored_size, raw]
    exact (ite_eq_right (by change ¬decide (a.size < a.size) = true; simp)).symm
  fun_cases stored t
  all_goals first | exact same _ rfl rfl | (rw [stored] <;> first | assumption | (split <;> rfl))

/-- A converted descendant requires the full representation even
when the containing head stays the same size. -/
theorem stored_packed (t : Ty)
    (reason : (layout t).storage.size < t.size ∨ Change.ofType t ≠ .same) :
    (stored t).schema = representation t := by
  rw [stored_schema]
  apply ite_eq_left
  unfold improves Change.beneficial
  split
  · next same => exact decide_eq_true (reason.resolve_right (not_not_intro same))
  · rfl

/-- The default value instance uses exactly the feasible budgets
for the ordered fields and their fixed side heads. -/
theorem value_storage_le_iff {α : Type} {t : Ty} [Value α t] (n : Nat) :
    (Shape.of α).span ≤ n ↔
      ∃ k, k + (layout t).side.size ≤ n ∧ (Request.ofType t).Fits 0 (k * 256) := by
  change (stored t).schema.access.storage.span ≤ n ↔ _
  rw [stored_size, layout_storage_le_iff]

/-- Executing the installed mapping setter replaces exactly one decoded
entry. A static key type admits function equality on the whole domain. -/
theorem Whole.set_key {α κ : Type} {a t : Ty} [Value κ a] [Value.Exact κ] [DecidableEq κ]
    (f : Whole t) (decode : t.denote → α)
    {c : Context} {ι : Operand} {m : Ref Ty.denote (.map a f.schema.access.storage)}
    {p : Place (.map a f.schema.access.storage)} {key : Expr Ty.denote a} {k : κ}
    {e : Expr Ty.denote t} {x : t.denote}
    (place : m.eval c = .ok p) (index : key.eval c = .ok (toVal k))
    (static : a.dynamic = false) (input : e.eval c = .ok x)
    (size : f.schema.access.Sized x) (s : State) :
    let _i : Storable α f.schema.access.storage (fun V => Cell V f.schema) := ⟨f.data decode⟩
    ∃ u, (∀ (ρ : Ty) (next : Unit → Stmt Ty.denote ι ρ),
      ((Keyed.get (m.as (κ → α)) key).set e ρ next).run c s = (next ()).run c u) ∧
      u.as (κ → α) p = Function.update (s.as (κ → α) p) k (decode x) ∧
      State.Kept (p.get (toVal k)) s u := by
  intro i
  have entry : (m.get key).eval c = .ok (p.get (toVal k)) := by
    obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok place
    simp only [Ref.get, Ref.eval, Path.eval, resolved, index, Except.ok_bind, Except.pure_eq]
    rfl
  obtain ⟨u, run, value, frame⟩ := f.set_decode (ι := ι) decode entry input size s
  exact ⟨u, run, frame.as_update value static, frame⟩

end Omegyu.Std.Packing
