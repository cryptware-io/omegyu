import Omegyu.Std.Finance.Interest.Kink
import Omegyu.Std.Finance.Interest.Law

/-! # Exact per-second rates from current utilization

Mutation checks on 2026-12-14 with a passing control. Allowing a zero
or full target or equal slopes broke `validate_iff`. Inverting the split
or using either slope for both segments broke `atUsage_iff`. Returning a
nonzero utilization when empty broke both `rate_ok` and `rate_total`.
Using a maximum instead of a minimum in the price specification broke
`below` and the connection to the DSL.
-/

namespace Omegyu.Std.Interest.Kink

variable {p : Kink} {a b u : Nat}

theorem checked (p : Kink) : (p.checked?).isSome = true ↔ p.Valid := by
  unfold checked?
  split <;> simp_all

theorem below (h : u ≤ p.target.toNat) :
    p.quote u = p.base.toNat + u * p.slope.toNat / 10 ^ 18 := by
  simp [quote, Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]

theorem above (h : p.target.toNat ≤ u) :
    p.quote u = p.quote p.target.toNat + (u - p.target.toNat) * p.jump.toNat / 10 ^ 18 := by
  rw [below (Nat.le_refl _)]
  simp [quote, Nat.min_eq_right h]

theorem monotone (p : Kink) (h : a ≤ b) : p.quote a ≤ p.quote b :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.div_le_div_right
    (Nat.mul_le_mul_right _ (by omega))) _) (Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega)))

theorem usage_le (ok : b ≤ a) : utilization a b ≤ 10 ^ 18 := by
  by_cases zero : a = 0
  · simp [utilization, zero]
  unfold utilization
  exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ ok))
    (Nat.le_of_eq (Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero zero)))

theorem bounded (p : Kink) (ok : b ≤ a) :
    p.base.toNat ≤ p.quote (utilization a b) ∧ p.quote (utilization a b) ≤ p.quote (10 ^ 18) :=
  ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), monotone p (usage_le ok)⟩

theorem utilization_mono (a : Nat) (more : b ≤ u) :
    utilization a b ≤ utilization a u :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ more)

theorem rate_mono (p : Kink) (a : Nat) (more : b ≤ u) :
    p.quote (utilization a b) ≤ p.quote (utilization a u) :=
  monotone p (utilization_mono a more)

variable {c : Context} {raw : Kink.Expr Ty.denote} {x r : U256}

private theorem segment {u v : Omegyu.Expr Ty.denote .u256} {m n : U256}
    (amount : u.eval c = .ok m) (slope : v.eval c = .ok n)
    (bound : m.toNat ≤ 10 ^ 18) :
    ∃ y : U256, (Math.mulDiv u v (.const wad)).eval c = .ok y ∧
      y.toNat = m.toNat * n.toNat / 10 ^ 18 := by
  have le : m.toNat * n.toNat / 10 ^ 18 ≤ n.toNat := by
    exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ bound))
      (Nat.le_of_eq (Nat.mul_div_cancel_left _ (by decide)))
  have fits := Nat.lt_of_le_of_lt le n.isLt
  rw [Math.mulDiv_eval amount slope rfl, ite_eq_right (show wad ≠ 0 by decide +kernel)]
  change (m.toNat * n.toNat / wad.toNat < 2 ^ 256) at fits
  rw [ite_eq_left fits]
  exact ⟨_, rfl, Nat.mod_eq_of_lt fits⟩

theorem atUsage_iff {arg : Omegyu.Expr Ty.denote .u256} (hx : arg.eval c = .ok x)
    (hp : raw.eval c = .ok (toVal p)) (bound : x.toNat ≤ 10 ^ 18) :
    (atUsage raw arg).eval c = .ok r ↔ r.toNat = p.quote x.toNat := by
  let low := Omegyu.Expr.ite (Omegyu.Expr.le arg raw.target) arg raw.target
  let l : U256 := if x ≤ p.target then x else p.target
  have lo : low.eval c = .ok l := by
    simp only [low, l, Expr.target, evm_simp, hp, hx, Values.get]
    change (decide (x ≤ p.target) = true ∧ _ ∨ ¬decide (x ≤ p.target) = true ∧ _)
    by_cases h : x ≤ p.target
    · exact Or.inl ⟨decide_eq_true h, congrArg _ (ite_eq_left h).symm⟩
    · exact Or.inr ⟨by simp [h], congrArg _ (ite_eq_right h).symm⟩
  have sl : raw.slope.eval c = .ok p.slope := by
    simp only [Expr.slope, evm_simp, hp, Values.get]; rfl
  have sj : raw.jump.eval c = .ok p.jump := by
    simp only [Expr.jump, evm_simp, hp, Values.get]; rfl
  have sb : raw.base.eval c = .ok p.base := by
    simp only [Expr.base, evm_simp, hp, Values.get]; rfl
  have size : l.toNat = min x.toNat p.target.toNat := by
    unfold l
    split <;> simp_all only [BitVec.le_def] <;> omega
  have small : l ≤ x := BitVec.le_def.mpr (by omega)
  have high : (arg - low).eval c = .ok (x - l) := by
    simp [evm_simp, hx, lo, BitVec.le_def.mp small]
  have sub : (x - l).toNat = x.toNat - l.toNat := by bv_omega
  have low_le := BitVec.le_def.mp small
  obtain ⟨m, paid, mp⟩ := segment lo sl (by omega)
  obtain ⟨n, cost, np⟩ := segment high sj (by omega)
  unfold atUsage
  rw [Omegyu.Expr.add_def, Omegyu.Expr.eval, Omegyu.Expr.add_def, Omegyu.Expr.eval]
  erw [sb, paid, cost]
  simp only [evm_simp]
  have value : p.quote x.toNat = p.base.toNat + m.toNat + n.toNat := by
    rw [quote, np, mp, sub, show x.toNat - l.toNat = x.toNat - p.target.toNat by omega, size]
  rw [value]
  simp
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, g, rfl⟩
    bv_omega
  · intro h
    have f : p.base.toNat + m.toNat < 2 ^ 256 := by omega
    have sum : (p.base + m).toNat = p.base.toNat + m.toNat := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt f
    have g : (p.base + m).toNat + n.toNat < 2 ^ 256 := by omega
    refine ⟨_, ⟨f, rfl⟩, g, BitVec.eq_of_toNat_eq ?_⟩
    erw [BitVec.toNat_add, Nat.mod_eq_of_lt g, sum, h]

variable {ι : Operand} {s post : State} {ρ : Ty} {z : ρ.denote} {supply debt : U256}

theorem validate_iff (hp : raw.eval c = .ok (toVal p)) (k : Unit → Stmt Ty.denote ι ρ) :
    (validate raw ρ k).run c s = .ok (z, post) ↔ p.Valid ∧ (k ()).run c s = .ok (z, post) := by
  simp only [validate, Expr.target, Expr.slope, Expr.jump, evm_simp, hp, Values.get]
  simp
  have fits : (∃ x, (atUsage raw (.const (toVal wad))).eval c = .ok x) ↔
      p.quote (10 ^ 18) < 2 ^ 256 := by
    simp only [atUsage_iff (arg := .const (toVal wad)) (x := wad) rfl hp (by decide +kernel)]
    constructor
    · rintro ⟨x, eq⟩
      exact eq ▸ x.isLt
    · intro fit
      exact ⟨BitVec.ofNat 256 _, Nat.mod_eq_of_lt fit⟩
  simp only [fits, Valid, BitVec.lt_def, and_assoc]
  rfl

theorem rate_ok (hp : raw.eval c = .ok (toVal p))
    {k : Omegyu.Expr Ty.denote .u256 → Stmt Ty.denote ι ρ}
    (ok : (rate raw (.var supply) (.var debt) ρ k).run c s =
      .ok (z, post)) :
    debt ≤ supply ∧ ∃ r : U256, r.toNat = p.quote (utilization supply.toNat debt.toNat) ∧
      (k (.var r)).run c s = .ok (z, post) := by
  simp only [rate, evm_simp] at ok
  simp at ok
  obtain ⟨le, u, usage, r, cost, run⟩ := ok
  have qty : u.toNat = utilization supply.toNat debt.toNat := by
    rcases usage with ⟨rfl, rfl⟩ | ⟨_, q⟩
    · simp [utilization]
    · exact (Math.mulDiv_ok rfl rfl rfl q).2
  have bound := usage_le (BitVec.le_def.mp le)
  rw [← qty] at bound
  exact ⟨le, r, qty ▸ (atUsage_iff rfl hp bound).mp cost, run⟩

/-- Every admitted curve yields a representable rate at every solvent
utilization, including an empty market and a fully borrowed market. -/
theorem rate_total (hp : raw.eval c = .ok (toVal p)) (valid : p.Valid)
    (funded : debt ≤ supply) (s : State) :
    ∃ r : U256, (rate (ι := ι) raw (.var supply) (.var debt)).toStmt.run c s = .ok (r, s) ∧
      r.toNat = p.quote (utilization supply.toNat debt.toNat) := by
  let u := utilization supply.toNat debt.toNat
  have le := BitVec.le_def.mp funded
  have bound : u ≤ 10 ^ 18 := usage_le le
  have sized : u < 2 ^ 256 := by omega
  have fits : p.quote u < 2 ^ 256 := Nat.lt_of_le_of_lt (bounded p le).2 valid.2.2.2
  obtain ⟨t, et⟩ : ∃ t : U256, t.toNat = u := ⟨⟨u, sized⟩, rfl⟩
  obtain ⟨r, er⟩ : ∃ r : U256, r.toNat = p.quote u :=
    ⟨⟨p.quote u, fits⟩, rfl⟩
  have cost : (atUsage raw (.var t)).eval c = .ok r :=
    (atUsage_iff (arg := .var t) (x := t) rfl hp (by rw [et]; exact bound)).mpr (by rw [et, er])
  refine ⟨r, ?_, er⟩
  simp only [rate, evm_simp]
  simp [funded]
  refine ⟨t, ?_, cost⟩
  by_cases empty : supply = 0#256
  · refine .inl ⟨empty, BitVec.eq_of_toNat_eq ?_⟩
    rw [et]
    simp [u, utilization, empty]
  · refine .inr ⟨empty, ?_⟩
    erw [Math.mulDiv_eval rfl rfl rfl, ite_eq_right empty]
    change debt.toNat * wad.toNat / supply.toNat < 2 ^ 256 at sized
    erw [ite_eq_left sized]
    apply congrArg Except.ok
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, et]
    exact Nat.mod_eq_of_lt sized

end Omegyu.Std.Interest.Kink
