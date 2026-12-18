import Omegyu.Compile.Law.Lower.Core
import Omegyu.Compile.Law.Lower.Inline

/-!
# Binding the words of a value

Fresh variables bound to the words of a value hold it (`rep_bind`),
and leave the other variables alone (`Env.bind`). Every represented
value occupies its declared width (`Leaves.length`).

On isolated copies of `Leaves`, dropping the tag bound or admitting
one extra word for each vector breaks `Leaves.length`. The unmodified
copy passes.
-/

namespace Omegyu

mutual
theorem Ty.tagsFit_of_small : (τ : Ty) → τ.small = true → τ.tagsFit = true
  | .tuple ts _, h => Values.tagsFit_of_small ts (Bool.and_eq_true_iff.mp h).2
  | .sum ts _ _, h => by
    simp only [Ty.small, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨h.1.1, Values.tagsFit_of_small ts h.2⟩
  | .vector a _ _, h => a.tagsFit_of_small (Bool.and_eq_true_iff.mp h).2
  | .array a, h => a.tagsFit_of_small h
  | .uint _, _ | .int _, _ | .fixed _, _ | .address, _ | .bool, _
  | .wide _, _ | .bytes, _ | .string, _ => rfl
theorem Values.tagsFit_of_small : (ts : List Ty) → Values.small ts = true →
    Values.tagsFit ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Values.small, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨t.tagsFit_of_small h.1, Values.tagsFit_of_small ts h.2⟩
end

theorem Ty.few_of_tagWords {n : Nat} (one : Ty.tagWords n = 1) : n < 2 ^ 256 := by
  unfold Ty.tagWords at one
  apply Nat.lt_of_not_ge
  intro ge
  have := Nat.div_pos ge (by decide : 0 < 2 ^ 256)
  omega

end Omegyu

namespace Omegyu.Compile.Sim

open LowerM

/-! ### Variables bound to a value's words -/

/-- Distinct variables bound to as many words read the words. -/
theorem map_bound : (vs : List Ir.Var) → {ρ : Ir.Vars} → {ws : List U256} → vs.Nodup →
    ws.length = vs.length → vs.map (ρ.bind vs ws) = ws
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, len => by simp at len
  | _ :: _, _, [], _, len => by simp at len
  | v :: vs, ρ, w :: ws, nodup, len => by
    rw [List.nodup_cons] at nodup
    simp only [List.map_cons, Ir.Vars.bind, List.headD_cons, List.tail_cons]
    rw [map_bound vs nodup.2 (by simpa using len), Inline.bind_other vs _ nodup.1]
    simp [Ir.Vars.set]

/-- Words read the same after variables at or past their bound are bound. -/
theorem Reads.eval_bind {n : Nat} {ws : List Ir.Expr} (reads : Reads n ws) (c : Ir.Context)
    (ρ : Ir.Vars) {vs : List Ir.Var} (above : ∀ v ∈ vs, n ≤ v) (vals : List U256) :
    ws.map (·.eval c (ρ.bind vs vals)) = ws.map (·.eval c ρ) := by
  apply List.map_congr_left
  intro e mem
  apply Ir.Expr.eval_congr
  intro u free
  have lt : u < n := reads e mem u free
  exact Inline.bind_other vs _ fun inn => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt (above u inn))

/-- Source variables keep their values when fresh variables are bound. -/
theorem Env.bind {c : Ir.Context} {Γ : Pairs Ty.denote Words} {ρ : Ir.Vars} {m : Ir.Machine}
    {lo n : Nat} (env : Env c Γ ρ m lo) (below : Below Γ n) {vs : List Ir.Var}
    (above : ∀ v ∈ vs, n ≤ v) (vals : List U256) : Env c Γ (ρ.bind vs vals) m lo := by
  intro p mem
  have rep := env p mem
  unfold Rep at rep ⊢
  rw [(below p mem).eval_bind c ρ above vals]
  exact rep

/-- Fresh variables, one after the other. -/
theorem Sat.freshVars' : (k : Nat) → {g : Lowering} → {Q : List Ir.Var → Lowering → Prop} →
    Q (List.range' g.nextVar k) { g with nextVar := g.nextVar + k } → Sat (freshVars k) g Q
  | 0, _, _, q => Sat.pure' q
  | k + 1, g, Q, q => by
    simp only [freshVars]
    refine Sat.bind (Sat.freshVar' (Sat.bind (Sat.freshVars' k (Sat.pure' ?_))))
    have shape : g.nextVar + 1 + k = g.nextVar + (k + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k]
    simp only [List.range'_succ] at q
    simpa only [shape] using q

/-- A fresh variable, from a state the step ends after. -/
theorem Sat.freshVar_le {g : Lowering} {Q : Ir.Var → Lowering → Prop}
    (q : ∀ g', g.Le g' → g'.nextVar = g.nextVar + 1 → Q g.nextVar g') : Sat freshVar g Q :=
  Sat.freshVar' (q _ ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩ rfl)

/-- Fresh variables, from a state the step ends after. -/
theorem Sat.freshVars_le {k : Nat} {g : Lowering} {Q : List Ir.Var → Lowering → Prop}
    (q : ∀ g', g.Le g' → g'.nextVar = g.nextVar + k → Q (List.range' g.nextVar k) g') :
    Sat (freshVars k) g Q :=
  Sat.freshVars' k (q _ ⟨Nat.le_add_right _ _, Nat.le_refl _, Nat.le_refl _, rfl⟩ rfl)

/-- Distinct variables bound to the words of a value are words of it. -/
theorem rep_bind {c : Ir.Context} {ρ : Ir.Vars} {m : Ir.Machine} {lo : Nat} {σ : Ty}
    {acc : σ.denote} {vs : List Ir.Var} {vals : List U256} (nodup : vs.Nodup)
    (len : vals.length = vs.length) (leaves : Leaves m.memory lo m.heap σ acc vals) :
    Rep c (ρ.bind vs vals) m lo σ acc (vs.map .var) := by
  unfold Rep
  rw [List.map_map]
  have read : ((·.eval c (ρ.bind vs vals)) ∘ Ir.Expr.var) = ρ.bind vs vals := funext fun _ => rfl
  rw [read, map_bound vs nodup len]
  exact leaves

/-! ### Values of as many words as their types -/

mutual
/-- Every represented value has its declared width. The sum clause of
`Leaves` carries the one-word tag bound, including for nested sums. -/
theorem Leaves.length {M : Ir.Memory} {lo heap : Nat} :
    (τ : Ty) → (v : τ.denote) → (ws : List U256) →
      Leaves M lo heap τ v ws → ws.length = τ.size
  | .tuple τs _, vs, ws, leaves => LeavesAll.length τs vs ws leaves
  | .vector _ _ _, _, _, leaves => leaves.1
  | .sum τs _ _, v, ws, leaves => by
    obtain ⟨⟨head, fits⟩, rest⟩ := leaves
    cases ws with
    | nil => cases head
    | cons w ws =>
      have each := LeavesAll.length τs _ ws rest
      simp only [Ty.size, Ty.tagWords, Nat.div_eq_of_lt fits, List.length_cons, each]
      omega
  | .uint _, v, ws, leaves | .int _, v, ws, leaves
  | .wide _, v, ws, leaves | .address, v, ws, leaves
  | .bool, v, ws, leaves | .fixed _, v, ws, leaves => by
    simp only [Leaves] at leaves
    subst leaves
    exact Ty.length_encode _ v rfl
  | .bytes, _, _, leaves | .string, _, _, leaves | .array _, _, _, leaves => by
    obtain ⟨p, rfl, _⟩ := leaves
    rfl

theorem LeavesAll.length {M : Ir.Memory} {lo heap : Nat} :
    (τs : List Ty) → (vs : Values τs) →
      (ws : List U256) → LeavesAll M lo heap τs vs ws → ws.length = Values.size τs
  | [], _, ws, leaves => by
    simp only [LeavesAll] at leaves
    subst leaves
    rfl
  | τ :: τs, (x, xs), ws, leaves => by
    simp only [LeavesAll] at leaves
    have first := Leaves.length τ x _ leaves.1
    have rest := LeavesAll.length τs xs _ leaves.2
    simp only [List.length_take, List.length_drop] at first rest
    simp only [Values.size]
    omega
end

end Omegyu.Compile.Sim
