import Omegyu.Compile.Law.Wide.Limbs

/-!
# The powers of two of a word, and inverses of odd words

Exact division by a word `d` takes from it the largest power of two
dividing it, `d &&& -d`, and inverts the odd rest modulo `2 ^ 256`. The
inverse starts as `3 * odd ^^^ 2`, right modulo `2 ^ 4`, and each Newton
step `x * (2 - odd * x)` doubles the bits that are right.
-/

namespace Omegyu.Compile.Wide

/-- A positive number is a power of two times an odd number. -/
theorem two_pow_mul_odd : (n : Nat) → 0 < n → ∃ t o, n = 2 ^ t * o ∧ o % 2 = 1
  | n, pos => by
    rcases Nat.mod_two_eq_zero_or_one n with even | odd
    · have half : 0 < n / 2 := by omega
      have : n / 2 < n := by omega
      obtain ⟨t, o, ht, ho⟩ := two_pow_mul_odd (n / 2) half
      refine ⟨t + 1, o, ?_, ho⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc, ← ht]
      omega
    · exact ⟨0, n, by simp, odd⟩

/-- The bits of a power of two times a number. -/
theorem testBit_two_pow_mul {t o : Nat} (i : Nat) :
    (2 ^ t * o).testBit i = (decide (t ≤ i) && o.testBit (i - t)) := by
  have := Nat.testBit_two_pow_mul_add o (b := 0) (i := t) (Nat.two_pow_pos t) i
  rw [Nat.add_zero] at this
  rw [this]
  by_cases h : i < t
  · simp [h, Nat.not_le.2 h]
  · simp [h, Nat.not_lt.1 h]

/-- `d &&& -d` is the largest power of two dividing a nonzero word. -/
theorem lowest_bit {d : U256} {t o : Nat} (hd : d.toNat = 2 ^ t * o) (odd : o % 2 = 1) :
    (d &&& (0 - d)).toNat = 2 ^ t := by
  have lt : t < 256 := by
    have : 2 ^ t ≤ d.toNat := by
      rw [hd]
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt this d.isLt)
  have bit : ∀ j, d.getLsbD j = (decide (t ≤ j) && o.testBit (j - t)) := by
    intro j
    rw [← BitVec.testBit_toNat, hd, testBit_two_pow_mul]
  have bit0 : o.testBit 0 = true := by
    rw [Nat.testBit_zero]
    simp [odd]
  have neg : (0 : U256) - d = -d := BitVec.zero_sub d
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, neg, BitVec.getLsbD_and, BitVec.getLsbD_neg, Nat.testBit_two_pow]
  by_cases hi : i < 256
  · rcases Nat.lt_trichotomy i t with below | rfl | above
    · rw [bit i]
      simp [Nat.not_le.2 below, Nat.ne_of_gt below]
    · have none : ¬∃ j, j < i ∧ d.getLsbD j = true := by
        rintro ⟨j, hj, dj⟩
        rw [bit j] at dj
        simp [Nat.not_le.2 hj] at dj
      rw [bit i]
      simp [bit0, hi, none]
    · have some : ∃ j, j < i ∧ d.getLsbD j = true :=
        ⟨t, above, by rw [bit t]; simp [bit0]⟩
      simp [hi, some, Nat.ne_of_lt above]
  · have : d.getLsbD i = false := by
      rw [← BitVec.testBit_toNat]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le d.isLt (Nat.pow_le_pow_right
        (by decide) (Nat.not_lt.1 hi)))
    rw [this]
    simp only [Bool.false_and, false_eq_decide_iff]
    omega

/-- `(2 ^ 256 - 2 ^ t) / 2 ^ t + 1`, as words: `2 ^ (256 - t)`, which wraps
to zero for `t = 0`. -/
theorem flip_toNat {twos : U256} {t : Nat} (ht : twos.toNat = 2 ^ t) (lt : t < 256) :
    ((0 - twos) / twos + 1).toNat = 2 ^ (256 - t) % 2 ^ 256 := by
  have split : 2 ^ 256 = 2 ^ t * 2 ^ (256 - t) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt lt)]
  have pos := Nat.two_pow_pos t
  have pos' := Nat.two_pow_pos (256 - t)
  have neg : (0 - twos).toNat = 2 ^ t * (2 ^ (256 - t) - 1) := by
    rw [BitVec.toNat_sub, ht, toNat_zero, Nat.add_zero, Nat.mul_sub_one, ← split,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, BitVec.toNat_udiv, neg, ht, Nat.mul_div_cancel_left _ pos]
  show (2 ^ (256 - t) - 1 + 1) % 2 ^ 256 = _
  rw [Nat.sub_add_cancel pos']

/-! ## Inverses of odd words -/

/-- A number modulo `M` differs from it by a multiple of `M`. -/
theorem dvd_mod_sub (n M : Nat) : (M : Int) ∣ ((n % M : Nat) : Int) - n := by
  rw [Int.natCast_emod, Int.emod_def]
  exact ⟨-(n / M : Int), by rw [Int.mul_neg]; omega⟩

/-- The start of the inverse, `3 * a ^^^ 2`, is right modulo `2 ^ 4`. -/
theorem newton_start {a : U256} (odd : a.toNat % 2 = 1) :
    (2 ^ 4 : Int) ∣
      (a.toNat : Int) * ((BitVec.ofNat 256 3 * a) ^^^ BitVec.ofNat 256 2).toNat - 1 := by
  have table : ∀ r, r < 16 → r % 2 = 1 → r * ((3 * r % 16) ^^^ 2) % 16 = 1 := by decide
  have low : ((BitVec.ofNat 256 3 * a) ^^^ BitVec.ofNat 256 2).toNat % 16 =
      (3 * (a.toNat % 16) % 16) ^^^ 2 := by
    rw [BitVec.toNat_xor, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (16 : Nat) = 2 ^ 4 from rfl, Nat.xor_mod_two_pow, Nat.mod_mod_of_dvd _
        (Nat.pow_dvd_pow 2 (by decide : 4 ≤ 256))]
    simp only [Nat.mul_mod, Nat.mod_mod]
  have prod : a.toNat * ((BitVec.ofNat 256 3 * a) ^^^ BitVec.ofNat 256 2).toNat % 16 = 1 := by
    rw [Nat.mul_mod, low]
    exact table _ (Nat.mod_lt _ (by decide)) (by omega)
  rw [← Int.natCast_mul]
  generalize a.toNat * ((BitVec.ofNat 256 3 * a) ^^^ BitVec.ofNat 256 2).toNat = p at prod ⊢
  omega

/-- A Newton step `x * (2 - a * x)` doubles the low bits in which `x` is an
inverse of `a`. -/
theorem newton_step {a x : U256} {k : Nat} (hk : 2 * k ≤ 256)
    (h : (2 ^ k : Int) ∣ (a.toNat : Int) * x.toNat - 1) :
    (2 ^ (2 * k) : Int) ∣
      (a.toNat : Int) * (x * (BitVec.ofNat 256 2 - a * x)).toNat - 1 := by
  have M : (2 ^ (2 * k) : Int) ∣ 2 ^ 256 := by
    have := Nat.pow_dvd_pow 2 hk
    exact_mod_cast Int.natCast_dvd_natCast.2 this
  have sq : (2 ^ (2 * k) : Int) ∣ ((a.toNat : Int) * x.toNat - 1) * (a.toNat * x.toNat - 1) := by
    rw [Nat.two_mul, Int.pow_add]
    exact Int.mul_dvd_mul h h
  have p := dvd_mod_sub (a.toNat * x.toNat) (2 ^ 256)
  have q := dvd_mod_sub (2 ^ 256 - (a.toNat * x.toNat % 2 ^ 256) + 2) (2 ^ 256)
  have r := dvd_mod_sub (x.toNat * ((2 ^ 256 - (a.toNat * x.toNat % 2 ^ 256) + 2) % 2 ^ 256))
    (2 ^ 256)
  rw [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [show (2 : Nat) % 2 ^ 256 = 2 from rfl]
  have lt := Nat.mod_lt (a.toNat * x.toNat) (Nat.two_pow_pos 256)
  generalize x.toNat * ((2 ^ 256 - a.toNat * x.toNat % 2 ^ 256 + 2) % 2 ^ 256) % 2 ^ 256 = Y
    at r ⊢
  generalize (2 ^ 256 - a.toNat * x.toNat % 2 ^ 256 + 2) % 2 ^ 256 = Q at q r
  generalize hm : a.toNat * x.toNat % 2 ^ 256 = Pm at p q lt
  rw [Int.natCast_add, Int.natCast_sub (Nat.le_of_lt lt)] at q
  rw [Int.natCast_mul] at p r
  have hM : ((2 ^ 256 : Nat) : Int) = 2 ^ 256 := by rw [Int.natCast_pow]; rfl
  rw [hM] at p q r
  have key : (a.toNat : Int) * Y - 1 = a.toNat * (Y - x.toNat * Q) +
      a.toNat * x.toNat * (Q - (2 ^ 256 - Pm + 2)) + a.toNat * x.toNat * 2 ^ 256 -
      a.toNat * x.toNat * (Pm - a.toNat * x.toNat) -
      ((a.toNat : Int) * x.toNat - 1) * (a.toNat * x.toNat - 1) := by
    grind
  rw [key]
  refine Int.dvd_sub (Int.dvd_sub (Int.dvd_add (Int.dvd_add ?_ ?_) ?_) ?_) sq
  · exact Int.dvd_trans (Int.dvd_trans M r) (Int.dvd_mul_left _ _)
  · exact Int.dvd_trans (Int.dvd_trans M q) (Int.dvd_mul_left _ _)
  · exact Int.dvd_trans M (Int.dvd_mul_left _ _)
  · exact Int.dvd_trans (Int.dvd_trans M p) (Int.dvd_mul_left _ _)

/-! ## Exact division of two words -/

/-- Two words less the remainder of their number by `d`, borrowing from the
high word: the number less the remainder. -/
theorem less_rem {h l r : U256} (hr : r.toNat ≤ h.toNat * 2 ^ 256 + l.toNat) :
    (h - Ir.ofBool (decide (l.toNat < r.toNat))).toNat * 2 ^ 256 + (l - r).toNat =
      h.toNat * 2 ^ 256 + l.toNat - r.toNat := by
  have := r.isLt
  have := l.isLt
  have := h.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, ofBool_toNat]
  by_cases lt : l.toNat < r.toNat
  · simp only [lt, decide_true, ite_true]
    have : 1 ≤ h.toNat := by
      rcases Nat.eq_zero_or_pos h.toNat with z | p
      · rw [z] at hr
        omega
      · exact p
    omega
  · simp only [lt, decide_false, Bool.false_eq_true, ite_false]
    omega

/-- A number below `2 ^ (m + t)` times `2 ^ m` plus a number below it,
modulo `2 ^ (m + t)`. -/
theorem shifted_mod {hi b m t : Nat} (hb : b < 2 ^ m) :
    (2 ^ m * hi + b) % 2 ^ (m + t) = 2 ^ m * (hi % 2 ^ t) + b := by
  rw [Nat.pow_add, Nat.mod_mul, Nat.add_comm (2 ^ m * hi), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hb, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hb,
    Nat.zero_add, Nat.add_comm]

/-- What `step` computes: the quotient of two words by `d`, given the
remainder, when the high word is below `d`. -/
theorem step_value {d h l r twos flip inv : U256} {t o : Nat} (hd : d.toNat = 2 ^ t * o)
    (ht : twos.toNat = 2 ^ t) (lt : t < 256) (hf : flip.toNat = 2 ^ (256 - t) % 2 ^ 256)
    (hinv : (2 ^ 256 : Int) ∣ (o : Int) * inv.toNat - 1) (hh : h.toNat < d.toNat)
    (hr : r.toNat = (h.toNat * 2 ^ 256 + l.toNat) % d.toNat) :
    ((((l - r) / twos) ||| ((h - Ir.ofBool (decide (l.toNat < r.toNat))) * flip)) * inv).toNat =
      (h.toNat * 2 ^ 256 + l.toNat) / d.toNat := by
  have dpos : 0 < d.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hh
  have opos : 0 < o := by
    rcases Nat.eq_zero_or_pos o with z | p
    · rw [z, Nat.mul_zero] at hd
      omega
    · exact p
  have split : 2 ^ 256 = 2 ^ t * 2 ^ (256 - t) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt lt)]
  generalize hN : h.toNat * 2 ^ 256 + l.toNat = N at hr
  have quot : N - r.toNat = d.toNat * (N / d.toNat) := by
    rw [hr]
    have := Nat.mod_add_div N d.toNat
    omega
  have fits : N / d.toNat < 2 ^ 256 := by
    apply Nat.div_lt_of_lt_mul
    have := l.isLt
    have : h.toNat + 1 ≤ d.toNat := hh
    have : (h.toNat + 1) * 2 ^ 256 ≤ d.toNat * 2 ^ 256 := Nat.mul_le_mul_right _ this
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have words := less_rem (h := h) (l := l) (r := r) (by rw [hN, hr]; exact Nat.mod_le _ _)
  rw [hN] at words
  generalize h - Ir.ofBool (decide (l.toNat < r.toNat)) = hi at words ⊢
  generalize l - r = lo at words ⊢
  -- The low word is a multiple of `2 ^ t`, as the whole number is.
  have dvd : 2 ^ t ∣ lo.toNat := by
    have whole : 2 ^ t ∣ hi.toNat * 2 ^ 256 + lo.toNat := by
      rw [words, quot, hd, Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    have : 2 ^ t ∣ hi.toNat * 2 ^ 256 := by
      rw [split, ← Nat.mul_assoc]
      exact Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
    exact (Nat.dvd_add_right this).1 whole
  have below : lo.toNat / 2 ^ t < 2 ^ (256 - t) := by
    apply Nat.div_lt_of_lt_mul
    rw [← split]
    exact lo.isLt
  have shifted : ((lo / twos) ||| (hi * flip)).toNat = (N / d.toNat * o) % 2 ^ 256 := by
    have m_eq : 256 - t + t = 256 := Nat.sub_add_cancel (Nat.le_of_lt lt)
    have exact : 2 ^ (256 - t) * hi.toNat + lo.toNat / 2 ^ t = N / d.toNat * o := by
      have e1 : N - r.toNat = 2 ^ t * (2 ^ (256 - t) * hi.toNat) + lo.toNat := by
        rw [← words, ← Nat.mul_assoc, ← split, Nat.mul_comm]
      have e2 : (N - r.toNat) / 2 ^ t = N / d.toNat * o := by
        rw [quot, hd, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos t),
          Nat.mul_comm]
      rw [← e2, e1, Nat.add_comm (2 ^ t * _) lo.toNat,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos t), Nat.add_comm]
    rw [BitVec.toNat_or, BitVec.toNat_udiv, BitVec.toNat_mul, ht, hf, Nat.mul_mod_mod,
      Nat.mul_comm hi.toNat]
    have hm := shifted_mod (hi := hi.toNat) (b := 0) (m := 256 - t) (t := t) (Nat.two_pow_pos _)
    rw [Nat.add_zero, Nat.add_zero, m_eq] at hm
    rw [hm, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt below, ← exact, ← shifted_mod below, m_eq]
  rw [BitVec.toNat_mul, shifted, Nat.mod_mul_mod]
  have cong : ((N / d.toNat * o * inv.toNat : Nat) : Int) % 2 ^ 256 =
      ((N / d.toNat : Nat) : Int) % 2 ^ 256 := by
    obtain ⟨e, he⟩ := hinv
    have one : (o : Int) * inv.toNat = 1 + 2 ^ 256 * e := by omega
    rw [Int.natCast_mul, Int.natCast_mul, Int.mul_assoc, one, Int.mul_add, Int.mul_one,
      Int.mul_left_comm, Int.add_mul_emod_self_left]
  have pow : ((2 ^ 256 : Nat) : Int) = 2 ^ 256 := by rw [Int.natCast_pow]; rfl
  rw [← pow, ← Int.natCast_emod, ← Int.natCast_emod] at cong
  rw [Int.ofNat_inj.1 cong, Nat.mod_eq_of_lt fits]

end Omegyu.Compile.Wide
