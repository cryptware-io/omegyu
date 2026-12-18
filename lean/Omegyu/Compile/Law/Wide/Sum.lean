import Omegyu.Compile.Law.Wide.Limbs

/-!
# Sums, differences and comparisons of limbs

The carry chain: limbs `x` and `y`, the least significant first, and a
carry in of 0 or 1 give limbs `r` and a carry out of 0 or 1 with

  `low r + 2 ^ (256 * n) * out = low x + low y + in`   (`sum_means`)

and the borrow chain

  `low r + low y + in = low x + 2 ^ (256 * n) * out`   (`difference_means`)

for `n` limbs, by induction on the limbs from the least significant: each
limb's sum is a word and a carry of 0 or 1 (`carry_step`, `borrow_step`).
Comparing limbs from the most significant is comparing the numbers they
make (`less_eval`).
-/

namespace Omegyu.Compile.Wide

/-! ## Expressions under construction -/

section
variable {c : Ir.Context} {ρ : Ir.Vars} {bs : Bindings} {g : Lowering}

theorem Means.un {op : Ir.Op1} {x : Ir.Expr} {u : U256} (hx : Means c ρ bs g x u) :
    Means c ρ bs g (.un op x) (op.eval u) :=
  ⟨Reads.un.2 hx.1, by simp only [Ir.Expr.eval, hx.2]⟩

theorem Means.bin {op : Ir.Op2} {x y : Ir.Expr} {u v : U256} (hx : Means c ρ bs g x u)
    (hy : Means c ρ bs g y v) : Means c ρ bs g (.bin op x y) (op.eval u v) :=
  ⟨Reads.bin.2 ⟨hx.1, hy.1⟩, by simp only [Ir.Expr.eval, hx.2, hy.2]⟩

theorem Means.tern {op : Ir.Op3} {x y z : Ir.Expr} {u v w : U256} (hx : Means c ρ bs g x u)
    (hy : Means c ρ bs g y v) (hz : Means c ρ bs g z w) :
    Means c ρ bs g (.tern op x y z) (op.eval u v w) :=
  ⟨Reads.tern.2 ⟨hx.1, hy.1, hz.1⟩, by simp only [Ir.Expr.eval, hx.2, hy.2, hz.2]⟩

theorem Means.lit (n : Nat) : Means c ρ bs g (Compile.lit n) (BitVec.ofNat 256 n) :=
  ⟨Reads.lit _ _, rfl⟩

theorem Means.word (w : U256) : Means c ρ bs g (.lit w) w := ⟨Reads.lit _ _, rfl⟩

/-- An expression that is the constant zero means zero. -/
theorem Means.isZero {e : Ir.Expr} {w : U256} (z : isZero e = true) (h : Means c ρ bs g e w) :
    w = 0 := by
  cases e with
  | lit v =>
    simp only [Wide.isZero, beq_iff_eq] at z
    rw [← h.2, z]
    rfl
  | _ => simp [Wide.isZero] at z

end

/-! ## Words of 0 or 1 -/

theorem ofBool_or (p q : Bool) : Ir.ofBool p ||| Ir.ofBool q = Ir.ofBool (p || q) := by
  cases p <;> cases q <;> rfl

theorem ofBool_and (p q : Bool) : Ir.ofBool p &&& Ir.ofBool q = Ir.ofBool (p && q) := by
  cases p <;> cases q <;> rfl

theorem ofBool_le (p : Bool) : (Ir.ofBool p).toNat ≤ 1 := by
  cases p <;> decide

theorem lt_eval (x y : U256) : Ir.Op2.eval .lt x y = Ir.ofBool (decide (x.toNat < y.toNat)) := by
  simp only [Ir.Op2.eval, BitVec.lt_def]

/-- A word of 0 or 1 is `ofBool` of whether it is 1. -/
theorem eq_ofBool {w : U256} (h : w.toNat ≤ 1) : w = Ir.ofBool (decide (w.toNat = 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [ofBool_toNat]
  simp only [decide_eq_true_eq]
  split <;> omega

/-! ## A limb of a sum or a difference -/

/-- A limb of a sum and the carry out of it, from a carry in. -/
theorem carry_step (x y cin : U256) (h : cin.toNat ≤ 1) :
    (Ir.ofBool (decide ((x + y).toNat < x.toNat)) |||
        Ir.ofBool (decide ((x + y + cin).toNat < (x + y).toNat))).toNat ≤ 1 ∧
      (x + y + cin).toNat + 2 ^ 256 * (Ir.ofBool (decide ((x + y).toNat < x.toNat)) |||
        Ir.ofBool (decide ((x + y + cin).toNat < (x + y).toNat))).toNat =
        x.toNat + y.toNat + cin.toNat := by
  rw [ofBool_or, ofBool_toNat]
  have := x.isLt
  have := y.isLt
  simp only [Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add]
  split <;> omega

/-- A limb of a sum without a carry in. -/
theorem carry_first (x y : U256) :
    (x + y).toNat + 2 ^ 256 * (Ir.ofBool (decide ((x + y).toNat < x.toNat))).toNat =
      x.toNat + y.toNat := by
  rw [ofBool_toNat]
  have := x.isLt
  have := y.isLt
  simp only [decide_eq_true_eq, BitVec.toNat_add]
  split <;> omega

/-- A limb of a difference and the borrow out of it, from a borrow in. -/
theorem borrow_step (x y bin : U256) (h : bin.toNat ≤ 1) :
    (Ir.ofBool (decide (x.toNat < y.toNat)) |||
        Ir.ofBool (decide ((x - y).toNat < bin.toNat))).toNat ≤ 1 ∧
      (x - y - bin).toNat + y.toNat + bin.toNat = x.toNat + 2 ^ 256 *
        (Ir.ofBool (decide (x.toNat < y.toNat)) |||
          Ir.ofBool (decide ((x - y).toNat < bin.toNat))).toNat := by
  rw [ofBool_or, ofBool_toNat]
  have := x.isLt
  have := y.isLt
  simp only [Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_sub]
  split <;> omega

/-- A limb of a difference without a borrow in. -/
theorem borrow_first (x y : U256) :
    (x - y).toNat + y.toNat =
      x.toNat + 2 ^ 256 * (Ir.ofBool (decide (x.toNat < y.toNat))).toNat := by
  rw [ofBool_toNat]
  have := x.isLt
  have := y.isLt
  simp only [decide_eq_true_eq, BitVec.toNat_sub]
  split <;> omega

/-- The number of limbs one more significant than the first. -/
theorem low_cons_width (w : U256) (ws : List U256) (n co : Nat) :
    low (w :: ws) + 2 ^ (256 * (n + 1)) * co =
      w.toNat + 2 ^ 256 * (low ws + 2 ^ (256 * n) * co) := by
  rw [low, pow_succ_width, Nat.mul_add, Nat.mul_comm (2 ^ (256 * n)) (2 ^ 256), Nat.mul_assoc,
    Nat.add_assoc]

/-! ## The carry chain -/

/-- The sum of limbs, the least significant first, plus a carry in. -/
theorem sum_means {c : Ir.Context} {ρ : Ir.Vars} :
    ∀ (xs ys : List Ir.Expr) (carry : Ir.Expr) {a b : List U256} {cin : U256}
      {bs bs' : Bindings} {g g' : Lowering} {rs : List Ir.Expr} {out : Ir.Expr},
    Ran (sum carry xs ys) bs g (rs, out) bs' g' →
    MeansAll c ρ bs g xs a → MeansAll c ρ bs g ys b → Means c ρ bs g carry cin →
    cin.toNat ≤ 1 → xs.length = ys.length →
    Grew bs g bs' g' ∧ ∃ r co, MeansAll c ρ bs' g' rs r ∧ Means c ρ bs' g' out co ∧
      co.toNat ≤ 1 ∧ r.length = xs.length ∧
      low r + 2 ^ (256 * xs.length) * co.toNat = low a + low b + cin.toNat
  | [], [], carry, a, b, cin, bs, bs', g, g', rs, out, h, ha, hb, hc, hc1, _ => by
    obtain ⟨heq, hbs, hg⟩ := Ran.pure h
    cases heq
    rw [hbs, hg]
    cases a with
    | cons => cases ha.length
    | nil =>
      cases b with
      | cons => cases hb.length
      | nil =>
        refine ⟨Grew.refl bs g, [], cin, MeansAll.nil c ρ bs g, hc, hc1, rfl, ?_⟩
        simp [low]
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, len => nomatch len
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, len => nomatch len
  | x :: xs, y :: ys, carry, a, b, cin, bs, bs', g, g', rs, out, h, ha, hb, hc, hc1, len => by
    cases a with
    | nil => cases ha.length
    | cons xa a =>
    cases b with
    | nil => cases hb.length
    | cons yb b =>
    rw [MeansAll.cons] at ha hb
    rw [Wide.sum] at h
    obtain ⟨x', bs₁, g₁, hx', h⟩ := Ran.bind h
    obtain ⟨grew₁, mx⟩ := name_means hx' ha.1
    obtain ⟨t, bs₂, g₂, ht, h⟩ := Ran.bind h
    obtain ⟨grew₂, mt⟩ := name_means ht (Means.bin (op := .add) mx (hb.1.grow grew₁))
    obtain ⟨cc, bs₃, g₃, hcc, h⟩ := Ran.bind h
    obtain ⟨grew₃, mcc⟩ := name_means hcc (Means.bin (op := .lt) mt (mx.grow grew₂))
    simp only [Ir.Op2.eval, BitVec.lt_def] at mt mcc
    have grew₁₃ := grew₁.trans (grew₂.trans grew₃)
    have len' : xs.length = ys.length := Nat.succ.inj len
    split at h
    · next z =>
      have cin0 := Means.isZero z hc
      obtain ⟨⟨rest, out'⟩, bs₄, g₄, hrec, h⟩ := Ran.bind h
      obtain ⟨heq, hbs, hg⟩ := Ran.pure h
      cases heq
      rw [hbs, hg]
      have first := carry_first xa yb
      obtain ⟨grew₄, r, co, mr, mco, co1, rlen, sum'⟩ :=
        sum_means xs ys cc hrec (ha.2.grow grew₁₃) (hb.2.grow grew₁₃) mcc (ofBool_le _) len'
      refine ⟨grew₁₃.trans grew₄, (xa + yb) :: r, co, MeansAll.cons.2 ⟨mt.grow (grew₃.trans grew₄),
        mr⟩, mco, co1, by simp [rlen], ?_⟩
      rw [List.length_cons, low_cons_width, sum', low, low, cin0, toNat_zero]
      omega
    · obtain ⟨sv, bs₄, g₄, hs, h⟩ := Ran.bind h
      obtain ⟨grew₄, ms⟩ := name_means hs (Means.bin (op := .add) (mt.grow grew₃)
        (hc.grow grew₁₃))
      obtain ⟨nc, bs₅, g₅, hnc, h⟩ := Ran.bind h
      obtain ⟨grew₅, mnc⟩ := name_means hnc (Means.bin (op := .or) (mcc.grow grew₄)
        (Means.bin (op := .lt) ms (mt.grow (grew₃.trans grew₄))))
      obtain ⟨⟨rest, out'⟩, bs₆, g₆, hrec, h⟩ := Ran.bind h
      obtain ⟨heq, hbs, hg⟩ := Ran.pure h
      cases heq
      rw [hbs, hg]
      have step := carry_step xa yb cin hc1
      simp only [Ir.Op2.eval, BitVec.lt_def] at mnc ms
      have grew₁₅ := grew₁₃.trans (grew₄.trans grew₅)
      obtain ⟨grew₆, r, co, mr, mco, co1, rlen, sum'⟩ :=
        sum_means xs ys nc hrec (ha.2.grow grew₁₅) (hb.2.grow grew₁₅) mnc step.1 len'
      refine ⟨grew₁₅.trans grew₆, (xa + yb + cin) :: r, co,
        MeansAll.cons.2 ⟨ms.grow (grew₅.trans grew₆), mr⟩, mco, co1, by simp [rlen], ?_⟩
      rw [List.length_cons, low_cons_width, sum', low, low]
      have := step.2
      omega

/-- The difference of limbs, the least significant first, minus a borrow in. -/
theorem difference_means {c : Ir.Context} {ρ : Ir.Vars} :
    ∀ (xs ys : List Ir.Expr) (borrow : Ir.Expr) {a b : List U256} {bin : U256}
      {bs bs' : Bindings} {g g' : Lowering} {rs : List Ir.Expr} {out : Ir.Expr},
    Ran (difference borrow xs ys) bs g (rs, out) bs' g' →
    MeansAll c ρ bs g xs a → MeansAll c ρ bs g ys b → Means c ρ bs g borrow bin →
    bin.toNat ≤ 1 → xs.length = ys.length →
    Grew bs g bs' g' ∧ ∃ r bo, MeansAll c ρ bs' g' rs r ∧ Means c ρ bs' g' out bo ∧
      bo.toNat ≤ 1 ∧ r.length = xs.length ∧
      low r + low b + bin.toNat = low a + 2 ^ (256 * xs.length) * bo.toNat
  | [], [], borrow, a, b, bin, bs, bs', g, g', rs, out, h, ha, hb, hc, hc1, _ => by
    obtain ⟨heq, hbs, hg⟩ := Ran.pure h
    cases heq
    rw [hbs, hg]
    cases a with
    | cons => cases ha.length
    | nil =>
      cases b with
      | cons => cases hb.length
      | nil =>
        refine ⟨Grew.refl bs g, [], bin, MeansAll.nil c ρ bs g, hc, hc1, rfl, ?_⟩
        simp [low]
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, len => nomatch len
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, len => nomatch len
  | x :: xs, y :: ys, borrow, a, b, bin, bs, bs', g, g', rs, out, h, ha, hb, hc, hc1, len => by
    cases a with
    | nil => cases ha.length
    | cons xa a =>
    cases b with
    | nil => cases hb.length
    | cons yb b =>
    rw [MeansAll.cons] at ha hb
    rw [Wide.difference] at h
    obtain ⟨x', bs₁, g₁, hx', h⟩ := Ran.bind h
    obtain ⟨grew₁, mx⟩ := name_means hx' ha.1
    obtain ⟨y', bs₂, g₂, hy', h⟩ := Ran.bind h
    obtain ⟨grew₂, my⟩ := name_means hy' (hb.1.grow grew₁)
    obtain ⟨d, bs₃, g₃, hd, h⟩ := Ran.bind h
    obtain ⟨grew₃, md⟩ := name_means hd (Means.bin (op := .sub) (mx.grow grew₂) my)
    obtain ⟨bb, bs₄, g₄, hbb, h⟩ := Ran.bind h
    obtain ⟨grew₄, mbb⟩ := name_means hbb (Means.bin (op := .lt) (mx.grow (grew₂.trans grew₃))
      (my.grow grew₃))
    simp only [Ir.Op2.eval, BitVec.lt_def] at md mbb
    have grew₁₄ := grew₁.trans (grew₂.trans (grew₃.trans grew₄))
    have len' : xs.length = ys.length := Nat.succ.inj len
    split at h
    · next z =>
      have bin0 := Means.isZero z hc
      obtain ⟨⟨rest, out'⟩, bs₅, g₅, hrec, h⟩ := Ran.bind h
      obtain ⟨heq, hbs, hg⟩ := Ran.pure h
      cases heq
      rw [hbs, hg]
      have first := borrow_first xa yb
      obtain ⟨grew₅, r, bo, mr, mbo, bo1, rlen, diff⟩ :=
        difference_means xs ys bb hrec (ha.2.grow grew₁₄) (hb.2.grow grew₁₄) mbb (ofBool_le _) len'
      refine ⟨grew₁₄.trans grew₅, (xa - yb) :: r, bo, MeansAll.cons.2 ⟨md.grow (grew₄.trans grew₅),
        mr⟩, mbo, bo1, by simp [rlen], ?_⟩
      rw [List.length_cons, low, low, low, bin0, toNat_zero, pow_succ_width,
        Nat.mul_comm (2 ^ (256 * xs.length)) (2 ^ 256), Nat.mul_assoc]
      omega
    · obtain ⟨e, bs₅, g₅, he, h⟩ := Ran.bind h
      obtain ⟨grew₅, me⟩ := name_means he (Means.bin (op := .sub) (md.grow grew₄)
        (hc.grow grew₁₄))
      obtain ⟨nb, bs₆, g₆, hnb, h⟩ := Ran.bind h
      obtain ⟨grew₆, mnb⟩ := name_means hnb (Means.bin (op := .or) (mbb.grow grew₅)
        (Means.bin (op := .lt) (md.grow (grew₄.trans grew₅)) (hc.grow (grew₁₄.trans grew₅))))
      obtain ⟨⟨rest, out'⟩, bs₇, g₇, hrec, h⟩ := Ran.bind h
      obtain ⟨heq, hbs, hg⟩ := Ran.pure h
      cases heq
      rw [hbs, hg]
      have step := borrow_step xa yb bin hc1
      simp only [Ir.Op2.eval, BitVec.lt_def] at mnb me
      have grew₁₆ := grew₁₄.trans (grew₅.trans grew₆)
      obtain ⟨grew₇, r, bo, mr, mbo, bo1, rlen, diff⟩ :=
        difference_means xs ys nb hrec (ha.2.grow grew₁₆) (hb.2.grow grew₁₆) mnb step.1 len'
      refine ⟨grew₁₆.trans grew₇, (xa - yb - bin) :: r, bo,
        MeansAll.cons.2 ⟨me.grow (grew₆.trans grew₇), mr⟩, mbo, bo1, by simp [rlen], ?_⟩
      rw [List.length_cons, low, low, low, pow_succ_width,
        Nat.mul_comm (2 ^ (256 * xs.length)) (2 ^ 256), Nat.mul_assoc]
      have := step.2
      omega

/-! ## Comparisons -/

/-- Numbers of as many limbs compare as their most significant limbs, then
as the rest. -/
theorem value_cons_lt (u v : U256) (us vs : List U256) (len : us.length = vs.length) :
    value (u :: us) < value (v :: vs) ↔ u.toNat < v.toNat ∨ (u = v ∧ value us < value vs) := by
  have hu := value_lt us
  have hv := value_lt vs
  rw [value, value, ← len]
  rw [← len] at hv
  rw [← BitVec.toNat_inj]
  generalize value us = a at hu ⊢
  generalize value vs = b at hv ⊢
  generalize 2 ^ (256 * us.length) = P at hu hv ⊢
  generalize u.toNat = x
  generalize v.toNat = y
  rcases Nat.lt_trichotomy x y with lt | rfl | gt
  · have := Nat.mul_le_mul_right P (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    constructor
    · intro _; exact .inl lt
    · intro _; omega
  · constructor
    · intro h; exact .inr ⟨rfl, by omega⟩
    · intro h; rcases h with h | ⟨_, h⟩ <;> omega
  · have := Nat.mul_le_mul_right P (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at this
    constructor
    · intro _; omega
    · intro h; rcases h with h | ⟨h, _⟩ <;> omega

/-- Comparing limbs from the most significant compares the numbers they
make. -/
theorem less_eval (c : Ir.Context) (ρ : Ir.Vars) : (xs ys : List Ir.Expr) →
    xs.length = ys.length →
    (less xs ys).eval c ρ =
      Ir.ofBool (decide (value (xs.map (·.eval c ρ)) < value (ys.map (·.eval c ρ))))
  | [], [], _ => rfl
  | [x], [y], _ => by
    simp only [less, Ir.Expr.eval, lt_eval, List.map_cons, List.map_nil, value, List.length_nil,
      Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  | x :: x' :: xs, y :: y' :: ys, len => by
    have len' : (x' :: xs).length = (y' :: ys).length := Nat.succ.inj len
    show (Ir.Expr.bin .or (.bin .lt x y)
      (.bin .and (.bin .eq x y) (less (x' :: xs) (y' :: ys)))).eval c ρ =
      Ir.ofBool (decide (value (x.eval c ρ :: (x' :: xs).map (·.eval c ρ)) <
        value (y.eval c ρ :: (y' :: ys).map (·.eval c ρ))))
    simp only [Ir.Expr.eval, less_eval c ρ (x' :: xs) (y' :: ys) len', ofBool_and,
      ofBool_or, Ir.Op2.eval]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, BitVec.lt_def]
    exact (value_cons_lt _ _ _ _ (by rw [List.length_map, List.length_map, len'])).symm
  | [], _ :: _, len | _ :: _, [], len => nomatch len
  | [_], _ :: _ :: _, len | _ :: _ :: _, [_], len => nomatch len

end Omegyu.Compile.Wide
