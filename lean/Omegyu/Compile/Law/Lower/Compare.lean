import Omegyu.Compile.Law.Lower.CompoundArray
import Omegyu.Compile.Law.Codec.Loop

/-!
# Equality flags

A comparison gives its continuation a boolean word. Any extra names it
binds preserve the caller's stable facts. Sequential comparisons can
therefore combine flags even when one or both walk buffers in memory.
-/

namespace Omegyu.Compile.Sim

open LowerM
open Codec (Does Stable)

def Flag (c : Ir.Context) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (make : (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code) (b : Bool) : Prop :=
  ∀ {post : Lowering → Ir.Outcome → Prop} (use : Ir.Expr → LowerM Ir.Code),
    (∀ e g₁, g.Le g₁ → Reads g₁.nextVar [e] → Sat (use e) g₁ fun k g₂ =>
      Does c k (fun s m => pre s m ∧ e.eval c s.vars = Ir.ofBool b) (post g₂)) →
    Sat (make use) g fun code g' => Does c code pre (post g')

def CompareLaw (a : Ty)
    (one : List Ir.Expr → List Ir.Expr → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code) : Prop :=
  ∀ {c : Ir.Context} {lo : Nat} (x y : a.denote) (xs ys : List Ir.Expr) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop), Stable g.nextVar pre →
    Reads g.nextVar xs → Reads g.nextVar ys → (∀ cells, c.cells = some cells → cells.hi ≤ lo) →
    (∀ s m, pre s m → Rep c s.vars m lo a x xs ∧ Rep c s.vars m lo a y ys) →
      Flag c g pre (one xs ys) (decide (x = y))

theorem ofBool_and (a b : Bool) : Ir.ofBool a &&& Ir.ofBool b = Ir.ofBool (a && b) := by
  cases a <;> cases b <;> decide

theorem ofBool_eq_one {a : Bool} (one : (1 : U256) = Ir.ofBool a) : a = true := by
  cases a
  · exact absurd one (by decide)
  · rfl

/-- The conjunction of two flags. -/
theorem both_eval (c : Ir.Context) (ρ : Ir.Vars) {x y : Ir.Expr} {a b : Bool}
    (ex : x.eval c ρ = Ir.ofBool a) (ey : y.eval c ρ = Ir.ofBool b) :
    (both x y).eval c ρ = Ir.ofBool (a && b) := by
  unfold both
  split
  · next _ =>
    simp only [Ir.Expr.eval] at ex
    rw [ofBool_eq_one ex, Bool.true_and]
    exact ey
  · next _ _ =>
    simp only [Ir.Expr.eval] at ey
    rw [ofBool_eq_one ey, Bool.and_true]
    exact ex
  · simp only [Ir.Expr.eval, Ir.Op2.eval, ex, ey, ofBool_and]

theorem Reads.both {n : Nat} {x y : Ir.Expr} (rx : Reads n [x]) (ry : Reads n [y]) :
    Reads n [Compile.both x y] := by
  unfold Compile.both
  split
  · exact ry
  · exact rx
  · exact Reads.bin rx ry

theorem ofBool_beq (a b : U256) : Ir.ofBool (a == b) = Ir.ofBool (decide (a = b)) := by
  by_cases same : a = b
  · simp [same]
  · have differ : (a == b) = false := by simpa using same
    simp [same, differ]

/-- Words compared one by one, their flags joined by `both`. -/
theorem foldl_both (c : Ir.Context) (ρ : Ir.Vars) :
    (xs ys : List Ir.Expr) → xs.length = ys.length → (acc : Ir.Expr) → (flag : Bool) →
      acc.eval c ρ = Ir.ofBool flag →
        ((List.zipWith (.bin .eq) xs ys).foldl Compile.both acc).eval c ρ =
          Ir.ofBool (flag && decide (xs.map (·.eval c ρ) = ys.map (·.eval c ρ)))
  | [], [], _, acc, flag, e => by simp [e]
  | x :: xs, y :: ys, length, acc, flag, e => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at length
    simp only [List.zipWith_cons_cons, List.foldl_cons, List.map_cons]
    have step : (Compile.both acc (.bin .eq x y)).eval c ρ =
        Ir.ofBool (flag && decide (x.eval c ρ = y.eval c ρ)) := by
      refine both_eval c ρ e ?_
      simp only [Ir.Expr.eval, Ir.Op2.eval, ofBool_beq]
    rw [foldl_both c ρ xs ys length _ _ step]
    simp only [List.cons.injEq, Bool.and_assoc, Bool.decide_and]
  | [], _ :: _, length, _, _, _ | _ :: _, [], length, _, _, _ => by simp at length

theorem Reads.foldl_both {n : Nat} :
    (es : List Ir.Expr) → (acc : Ir.Expr) → Reads n [acc] → Reads n es →
      Reads n [es.foldl Compile.both acc]
  | [], _, racc, _ => racc
  | e :: es, acc, racc, res =>
    Reads.foldl_both es _ (Reads.both racc (res.sub fun _ mem => by
      rw [List.mem_singleton.mp mem]; exact List.mem_cons_self))
      (res.sub fun _ mem => List.mem_cons_of_mem _ mem)

theorem Reads.zipWith_eq {n : Nat} :
    (xs ys : List Ir.Expr) → Reads n xs → Reads n ys → Reads n (List.zipWith (.bin .eq) xs ys)
  | [], _, _, _ | _ :: _, [], _, _ => fun _ mem => by simp at mem
  | x :: xs, y :: ys, rx, ry => by
    simp only [List.zipWith_cons_cons]
    refine Codec.Reads.cons.mpr ⟨Reads.bin (rx.sub fun _ mem => ?_) (ry.sub fun _ mem => ?_),
      Reads.zipWith_eq xs ys (rx.sub fun _ mem => List.mem_cons_of_mem _ mem)
        (ry.sub fun _ mem => List.mem_cons_of_mem _ mem)⟩
    · rw [List.mem_singleton.mp mem]; exact List.mem_cons_self
    · rw [List.mem_singleton.mp mem]; exact List.mem_cons_self

variable {c : Ir.Context} {g : Lowering} {pre : Ir.Scope → Ir.Machine → Prop}

theorem Flag.expr {b : Bool} {e : Ir.Expr} (reads : Reads g.nextVar [e])
    (holds : ∀ s m, pre s m → e.eval c s.vars = Ir.ofBool b) :
    Flag c g pre (fun use => use e) b := by
  intro post use cont
  exact (cont e g (.refl g) reads).mono fun _ _ d => d.weaken fun s m h => ⟨h, holds s m h⟩

theorem Flag.and {a b : Bool}
    {first rest : (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code}
    (stable : Stable g.nextVar pre) (left : Flag c g pre first a)
    (right : ∀ g' pre', g.Le g' → Stable g'.nextVar pre' →
      (∀ s m, pre' s m → pre s m) → Flag c g' pre' rest b) :
    Flag c g pre (fun use => first fun x => rest fun y => use (both x y)) (a && b) := by
  intro post use cont
  refine left _ fun x g₁ le₁ rx => ?_
  refine right g₁ _ le₁ ((stable.mono le₁.vars).and (Codec.Stable.eval rx _))
    (fun _ _ h => h.1) _ fun y g₂ le₂ ry => ?_
  exact (cont _ _ (le₁.trans le₂) (Reads.both (rx.mono le₂.vars) ry)).mono
    fun _ _ d => d.weaken fun s _ h => ⟨h.1.1, both_eval c s.vars h.1.2 h.2⟩

theorem equalWord_law (a : Ty) (static : a.dynamic = false)
    (encoded : ∀ M lo heap v ws, Leaves M lo heap a v ws → ws = a.encode v) :
    CompareLaw a equalWord := by
  intro c lo u w xs ys g pre _ rx ry _ reps post use cont
  unfold equalWord
  refine Sat.bind (oneWord_sat fun x hx => Sat.bind (oneWord_sat fun y hy => ?_))
  subst hx hy
  refine (cont _ g (.refl g) (Reads.bin rx ry)).mono fun _ _ d => d.weaken fun s m h => ⟨h, ?_⟩
  obtain ⟨eu, ew⟩ := reps s m h
  have ex := encoded _ _ _ _ _ eu
  have ey := encoded _ _ _ _ _ ew
  simp only [Ir.Expr.eval, Ir.Op2.eval, ofBool_beq]
  refine congrArg Ir.ofBool (decide_eq_decide.mpr ?_)
  rw [← Ty.encode_inj _ (Ty.fits_of_static _ u static) (Ty.fits_of_static _ w static), ← ex, ← ey]
  simp

end Omegyu.Compile.Sim
