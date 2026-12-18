import Omegyu.Compile.Law.Wide.Join
import Omegyu.Compile.Law.Wide.Twos

/-!
# Division by a word

The laws of the code that divides limbs by a nonzero word: `exact` shares
the power of two in the divisor and the inverse of its odd part, `step`
divides two words by it exactly given the remainder, `wrapped` and
`remainder` give remainders of two words, and `byWord` goes from the top
limb down.
-/

namespace Omegyu.Compile.Wide

/-- What `exact` shares for a nonzero word `dw = 2 ^ t * o`, `o` odd: the
power `2 ^ t`, `2 ^ (256 - t)` modulo `2 ^ 256`, and an inverse of `o`. -/
def Shares (dw tw fl inv : U256) : Prop :=
  ∃ t o, dw.toNat = 2 ^ t * o ∧ t < 256 ∧ tw.toNat = 2 ^ t ∧
    fl.toNat = 2 ^ (256 - t) % 2 ^ 256 ∧ (2 ^ 256 : Int) ∣ (o : Int) * inv.toNat - 1

theorem div_eval {x y : U256} (nz : y ≠ 0) : Ir.Op2.eval .div x y = x / y := by
  simp only [Ir.Op2.eval, nz, ite_false]

theorem mod_eval {x y : U256} (nz : y ≠ 0) : Ir.Op2.eval .mod x y = x % y := by
  simp only [Ir.Op2.eval, nz, ite_false]

theorem ne_zero_of_toNat {x : U256} {n : Nat} (h : x.toNat = n) (pos : 0 < n) : x ≠ 0 := by
  intro z
  rw [z, toNat_zero] at h
  omega

section
variable {c : Ir.Context} {ρ : Ir.Vars}

/-- The words `exact` names: the power of two in a nonzero word, the
`flip` of it, and the inverse of the odd part. -/
theorem exact_means {d : Ir.Expr} {dw : U256} {bs bs' : Bindings} {g g' : Lowering} {e : Exact}
    (h : Ran (exact d) bs g e bs' g') (hd : Means c ρ bs g d dw) (nz : dw ≠ 0) :
    Grew bs g bs' g' ∧ ∃ tw fl inv, Means c ρ bs' g' e.twos tw ∧ Means c ρ bs' g' e.flip fl ∧
      Means c ρ bs' g' e.inverse inv ∧ Shares dw tw fl inv := by
  obtain ⟨t, o, hto, odd⟩ := two_pow_mul_odd dw.toNat (by
    rcases Nat.eq_zero_or_pos dw.toNat with z | p
    · exact absurd ((zero_iff dw).2 z) nz
    · exact p)
  have twos_eq := lowest_bit hto odd
  have lt : t < 256 := by
    have : 2 ^ t ≤ dw.toNat := by
      rw [hto]
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt this dw.isLt)
  unfold exact at h
  obtain ⟨twos, bs₁, g₁, h₁, h⟩ := Ran.bind h
  obtain ⟨grew₁, mt⟩ := name_means h₁ (Means.bin hd (Means.bin (Means.lit 0) hd))
  have tw_eq : (Ir.Op2.eval .and dw (Ir.Op2.eval .sub (BitVec.ofNat 256 0) dw)).toNat = 2 ^ t :=
    twos_eq
  generalize Ir.Op2.eval .and dw (Ir.Op2.eval .sub (BitVec.ofNat 256 0) dw) = tw at mt tw_eq
  have twnz := ne_zero_of_toNat tw_eq (Nat.two_pow_pos t)
  obtain ⟨odd', bs₂, g₂, h₂, h⟩ := Ran.bind h
  obtain ⟨grew₂, mo⟩ := name_means h₂ (Means.bin (hd.grow grew₁) mt)
  rw [div_eval twnz] at mo
  have ow : (dw / tw).toNat = o := by
    rw [BitVec.toNat_udiv, tw_eq, hto, Nat.mul_div_cancel_left _ (Nat.two_pow_pos t)]
  obtain ⟨flip, bs₃, g₃, h₃, h⟩ := Ran.bind h
  obtain ⟨grew₃, mf⟩ := name_means h₃
    (Means.bin (Means.bin (Means.bin (Means.lit 0) (mt.grow grew₂)) (mt.grow grew₂)) (Means.lit 1))
  rw [div_eval twnz] at mf
  have fl_eq := flip_toNat tw_eq lt
  obtain ⟨inv₀, bs₄, g₄, h₄, h⟩ := Ran.bind h
  obtain ⟨grew₄, mi⟩ := name_means h₄
    (Means.bin (Means.bin (Means.lit 3) (mo.grow grew₃)) (Means.lit 2))
  obtain ⟨inv, bs₅, g₅, h₅, h⟩ := Ran.bind h
  obtain ⟨rfl, rfl, rfl⟩ := Ran.pure h
  have start := newton_start (a := dw / tw) (by rw [ow]; exact odd)
  have loop := Ran.forIn (List.range 6) _
    (fun i inv bs g => Grew bs₄ g₄ bs g ∧ ∃ w, Means c ρ bs g inv w ∧
      (2 ^ (2 ^ (i + 2)) : Int) ∣ ((dw / tw).toNat : Int) * w.toNat - 1)
    (by
      intro i hi inv bs g r bs' g' ⟨grew, w, mw, dvd⟩ ran
      obtain ⟨x, bs'', g'', hx, ran⟩ := Ran.bind ran
      obtain ⟨rfl, rfl, rfl⟩ := Ran.pure ran
      obtain ⟨grew', mx⟩ := name_means hx
        (Means.bin mw (Means.bin (Means.lit 2)
          (Means.bin ((mo.grow (grew₃.trans grew₄)).grow grew) mw)))
      refine ⟨x, rfl, grew.trans grew', _, mx, ?_⟩
      have := newton_step (a := dw / tw) (x := w) (k := 2 ^ (i + 2)) ?_ dvd
      · have e : 2 * 2 ^ (i + 2) = 2 ^ (i + 1 + 2) := by
          rw [show i + 1 + 2 = (i + 2) + 1 by omega, Nat.pow_succ 2 (i + 2), Nat.mul_comm]
        rw [e] at this
        exact this
      · rw [List.length_range] at hi
        have : 2 ^ (i + 2) * 2 ≤ 2 ^ 8 := by
          rw [← Nat.pow_succ]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        omega)
    ⟨Grew.refl bs₄ g₄, _, mi, start⟩ h₅
  obtain ⟨grew₅, w, mw, dvd⟩ := loop
  rw [List.length_range, show 2 ^ (6 + 2) = 256 from rfl, ow] at dvd
  refine ⟨grew₁.trans (grew₂.trans (grew₃.trans (grew₄.trans grew₅))), tw, _, w,
    ((mt.grow grew₂).grow (grew₃.trans (grew₄.trans grew₅))),
    (mf.grow (grew₄.trans grew₅)), mw, t, o, hto, lt, tw_eq, fl_eq, dvd⟩

/-- `step` gives the quotient of two words by a nonzero word, given the
remainder, when the high word is below the divisor. -/
theorem step_means {e : Exact} {high low rem q : Ir.Expr} {dw tw fl inv hw lw : U256}
    {bs bs' : Bindings} {g g' : Lowering} (h : Ran (step e high low rem) bs g q bs' g')
    (ht : Means c ρ bs g e.twos tw) (hf : Means c ρ bs g e.flip fl)
    (hi : Means c ρ bs g e.inverse inv) (sh : Shares dw tw fl inv)
    (hh : Means c ρ bs g high hw) (hl : Means c ρ bs g low lw)
    (hr : Means c ρ bs g rem (BitVec.ofNat 256 ((hw.toNat * 2 ^ 256 + lw.toNat) % dw.toNat)))
    (lt : hw.toNat < dw.toNat) :
    Grew bs g bs' g' ∧
      Means c ρ bs' g' q (BitVec.ofNat 256 ((hw.toNat * 2 ^ 256 + lw.toNat) / dw.toNat)) := by
  obtain ⟨t, o, hto, tlt, tw_eq, fl_eq, dvd⟩ := sh
  have twnz := ne_zero_of_toNat tw_eq (Nat.two_pow_pos t)
  unfold step at h
  obtain ⟨lo, bs₁, g₁, h₁, h⟩ := Ran.bind h
  obtain ⟨grew₁, mlo⟩ := name_means h₁ (Means.bin hl hr)
  obtain ⟨sh, bs₂, g₂, h₂, h⟩ := Ran.bind h
  obtain ⟨grew₂, msh⟩ := name_means h₂ (Means.bin (Means.bin mlo (ht.grow grew₁))
    (Means.bin (Means.bin (hh.grow grew₁) (Means.bin (hl.grow grew₁) (hr.grow grew₁)))
      (hf.grow grew₁)))
  obtain ⟨grew₃, mq⟩ := name_means h (Means.bin msh ((hi.grow grew₁).grow grew₂))
  refine ⟨grew₁.trans (grew₂.trans grew₃), ?_⟩
  have rlt : (hw.toNat * 2 ^ 256 + lw.toNat) % dw.toNat < 2 ^ 256 :=
    Nat.lt_trans (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)) dw.isLt
  have value := step_value (r := BitVec.ofNat 256 ((hw.toNat * 2 ^ 256 + lw.toNat) % dw.toNat))
    (l := lw) hto tw_eq tlt fl_eq dvd lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt rlt])
  have fits : (hw.toNat * 2 ^ 256 + lw.toNat) / dw.toNat < 2 ^ 256 := by
    rw [← value]
    exact BitVec.isLt _
  simp only [Ir.Op2.eval, twnz, ite_false, BitVec.lt_def] at mq
  have eq := BitVec.eq_of_toNat_eq (y := BitVec.ofNat 256 ((hw.toNat * 2 ^ 256 + lw.toNat) /
    dw.toNat)) (value.trans (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]))
  rw [eq] at mq
  exact mq

/-- `wrapped` gives `2 ^ 256` modulo a nonzero word. -/
theorem wrapped_means {d b : Ir.Expr} {dw : U256} {bs bs' : Bindings} {g g' : Lowering}
    (h : Ran (wrapped d) bs g b bs' g') (hd : Means c ρ bs g d dw) (nz : dw ≠ 0) :
    Grew bs g bs' g' ∧ Means c ρ bs' g' b (BitVec.ofNat 256 (2 ^ 256 % dw.toNat)) := by
  obtain ⟨grew, mb⟩ := name_means h (Means.bin (Means.bin (Means.lit 0) hd) hd)
  refine ⟨grew, ?_⟩
  rw [mod_eval nz] at mb
  have eq : Ir.Op2.eval .sub (BitVec.ofNat 256 0) dw % dw =
      BitVec.ofNat 256 (2 ^ 256 % dw.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have := dw.isLt
    have pos : 0 < dw.toNat := by
      rcases Nat.eq_zero_or_pos dw.toNat with z | p
      · exact absurd ((zero_iff dw).2 z) nz
      · exact p
    have s : (Ir.Op2.eval .sub (BitVec.ofNat 256 0) dw).toNat = 2 ^ 256 - dw.toNat := by
      show (BitVec.ofNat 256 0 - dw).toNat = _
      rw [BitVec.toNat_sub, toNat_ofNat_zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    have wrap : (2 ^ 256 - dw.toNat) % dw.toNat = 2 ^ 256 % dw.toNat := by
      have : 2 ^ 256 = (2 ^ 256 - dw.toNat) + dw.toNat := by omega
      conv => rhs; rw [this]
      rw [Nat.add_mod_right]
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, s, wrap,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ pos) dw.isLt)]
  rw [eq] at mb
  exact mb

/-- `remainder` gives the remainder of two words by a nonzero word, given
`2 ^ 256` modulo it. -/
theorem remainder_means {base d high low r : Ir.Expr} {dw hw lw : U256} {bs bs' : Bindings}
    {g g' : Lowering} (h : Ran (remainder base d high low) bs g r bs' g')
    (hb : Means c ρ bs g base (BitVec.ofNat 256 (2 ^ 256 % dw.toNat)))
    (hd : Means c ρ bs g d dw) (hh : Means c ρ bs g high hw) (hl : Means c ρ bs g low lw)
    (nz : dw ≠ 0) :
    Grew bs g bs' g' ∧
      Means c ρ bs' g' r (BitVec.ofNat 256 ((hw.toNat * 2 ^ 256 + lw.toNat) % dw.toNat)) := by
  obtain ⟨grew, mr⟩ := name_means h (Means.tern (Means.tern hh hb hd) hl hd)
  refine ⟨grew, ?_⟩
  simp only [Ir.Op3.eval, nz, ite_false] at mr
  have pos : 0 < dw.toNat := by
    rcases Nat.eq_zero_or_pos dw.toNat with z | p
    · exact absurd ((zero_iff dw).2 z) nz
    · exact p
  have small : ∀ n, n % dw.toNat < 2 ^ 256 := fun n => Nat.lt_trans (Nat.mod_lt _ pos) dw.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (small _),
    Nat.mod_eq_of_lt (small _), Nat.mul_mod_mod, Nat.mod_add_mod] at mr
  exact mr

/-- The limbs of a number with one more limb at the bottom. -/
theorem ofNat_snoc (n a b : Nat) (hb : b < 2 ^ 256) :
    Limbs.ofNat (n + 1) (a * 2 ^ 256 + b) = Limbs.ofNat n a ++ [BitVec.ofNat 256 b] := by
  refine (eq_ofNat.2 ⟨by simp, ?_⟩).symm
  have hv : value [BitVec.ofNat 256 b] = b := by
    show (BitVec.ofNat 256 b).toNat * 2 ^ (256 * 0) + 0 = b
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
    simp
  rw [value_append, value_ofNat, hv, List.length_singleton, Nat.mul_one, pow_succ_width,
    Nat.mul_comm (2 ^ (256 * n)) (2 ^ 256), Nat.mod_mul, Nat.add_comm (a * 2 ^ 256) b,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos 256), Nat.div_eq_of_lt hb, Nat.zero_add,
    Nat.add_comm, Nat.mul_comm]

theorem MeansAll.getElem {es : List Ir.Expr} {ws : List U256} {bs : Bindings} {g : Lowering}
    (h : MeansAll c ρ bs g es ws) (i : Nat) (hi : i < es.length) :
    Means c ρ bs g es[i] (ws[i]'(by rw [← h.length]; exact hi)) := by
  obtain ⟨reads, rfl⟩ := h
  exact ⟨reads _ (List.getElem_mem hi), (List.getElem_map ..).symm⟩

/-- A step of long division by `D`: the quotient and the remainder of a
number with a limb more. -/
theorem long_step (V D l : Nat) (pos : 0 < D) :
    (V * 2 ^ 256 + l) / D = V / D * 2 ^ 256 + (V % D * 2 ^ 256 + l) / D ∧
      (V * 2 ^ 256 + l) % D = (V % D * 2 ^ 256 + l) % D := by
  have hV := (Nat.div_add_mod V D).symm
  generalize V / D = q at hV ⊢
  generalize V % D = r at hV ⊢
  subst hV
  have e : (D * q + r) * 2 ^ 256 + l = (r * 2 ^ 256 + l) + D * (q * 2 ^ 256) := by grind
  rw [e, Nat.add_mul_div_left _ _ pos, Nat.add_mul_mod_self_left]
  exact ⟨Nat.add_comm _ _, rfl⟩

/-- A word as the remainder by a nonzero word. -/
theorem umod_eq {x d : U256} (nz : d ≠ 0) : x % d = BitVec.ofNat 256 (x.toNat % d.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have pos : 0 < d.toNat := by
    rcases Nat.eq_zero_or_pos d.toNat with z | p
    · exact absurd ((zero_iff d).2 z) nz
    · exact p
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ pos) d.isLt)]

/-- A word as the quotient by a word. -/
theorem udiv_eq (x d : U256) : x / d = BitVec.ofNat 256 (x.toNat / d.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

theorem value_snoc (l : List U256) (w : U256) : value (l ++ [w]) = value l * 2 ^ 256 + w.toNat := by
  rw [value_append, List.length_singleton, Nat.mul_one]
  simp [value]

/-- The number of the first `i + 1` limbs from the first `i`. -/
theorem value_take_succ (x0 : U256) (xr : List U256) (i : Nat) (hi : i < xr.length) :
    value (x0 :: xr.take (i + 1)) = value (x0 :: xr.take i) * 2 ^ 256 + xr[i].toNat := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, ← List.cons_append,
    value_snoc]

/-- A digit of long division by `d` fits a word when the remainder is below `d`. -/
theorem digit_lt {r d l : Nat} (hr : r < d) (hl : l < 2 ^ 256) :
    (r * 2 ^ 256 + l) / d < 2 ^ 256 := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have : (r + 1) * 2 ^ 256 ≤ d * 2 ^ 256 := Nat.mul_le_mul_right _ hr
  rw [Nat.mul_comm (2 ^ 256) d]
  rw [Nat.succ_mul] at this
  omega

/-- A remainder by `dw` as a word: it fits. -/
theorem toNat_ofNat_mod {dw : U256} (pos : 0 < dw.toNat) (n : Nat) :
    (BitVec.ofNat 256 (n % dw.toNat)).toNat = n % dw.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ pos) dw.isLt)]

/-- A turn of `byWord`: the next limb named, and the remainder of the number
with it. -/
theorem byWord_turn {base d low r low' rem : Ir.Expr} {dw lw : U256} {V : Nat}
    {bs bs₁ bs₂ : Bindings} {g g₁ g₂ : Lowering} (hl : Ran (name low) bs g low' bs₁ g₁)
    (hrem : Ran (remainder base d r low') bs₁ g₁ rem bs₂ g₂)
    (mb : Means c ρ bs g base (BitVec.ofNat 256 (2 ^ 256 % dw.toNat)))
    (hd : Means c ρ bs g d dw) (mr : Means c ρ bs g r (BitVec.ofNat 256 (V % dw.toNat)))
    (ml : Means c ρ bs g low lw) (nz : dw ≠ 0) :
    Grew bs g bs₁ g₁ ∧ Grew bs₁ g₁ bs₂ g₂ ∧ Means c ρ bs₁ g₁ low' lw ∧
      Means c ρ bs₂ g₂ rem
        (BitVec.ofNat 256 ((V % dw.toNat * 2 ^ 256 + lw.toNat) % dw.toNat)) := by
  have pos : 0 < dw.toNat := by
    rcases Nat.eq_zero_or_pos dw.toNat with z | p
    · exact absurd ((zero_iff dw).2 z) nz
    · exact p
  obtain ⟨gl, ml'⟩ := name_means hl ml
  obtain ⟨gr, mrem⟩ := remainder_means hrem (mb.grow gl) (hd.grow gl) (mr.grow gl) ml' nz
  rw [toNat_ofNat_mod pos] at mrem
  exact ⟨gl, gr, ml', mrem⟩

/-- Division of limbs, the most significant first, by a nonzero word: the
remainder and, when asked for, the limbs of the quotient. -/
theorem byWord_means {quotient : Bool} {xs : List Ir.Expr} {d : Ir.Expr} {xw : List U256}
    {dw : U256} {bs bs' : Bindings} {g g' : Lowering} {qs : List Ir.Expr} {r : Ir.Expr}
    (h : Ran (byWord quotient xs d) bs g (qs, r) bs' g')
    (hx : MeansAll c ρ bs g xs xw) (hd : Means c ρ bs g d dw) (nz : dw ≠ 0) (ne : xw ≠ []) :
    Grew bs g bs' g' ∧ Means c ρ bs' g' r (BitVec.ofNat 256 (value xw % dw.toNat)) ∧
      (quotient = true →
        MeansAll c ρ bs' g' qs (Limbs.ofNat xw.length (value xw / dw.toNat))) := by
  have pos : 0 < dw.toNat := by
    rcases Nat.eq_zero_or_pos dw.toNat with z | p
    · exact absurd ((zero_iff dw).2 z) nz
    · exact p
  cases xs with
  | nil =>
    have := hx.length
    rw [List.length_nil] at this
    exact absurd (List.length_eq_zero_iff.1 this.symm) ne
  | cons top rest =>
  cases xw with
  | nil => exact absurd rfl ne
  | cons x0 xr =>
  rw [MeansAll.cons] at hx
  obtain ⟨mtop, mrest⟩ := hx
  unfold byWord at h
  obtain ⟨top', bs₁, g₁, h₁, h⟩ := Ran.bind h
  obtain ⟨grew₁, mt⟩ := name_means h₁ mtop
  obtain ⟨r₀, bs₂, g₂, h₂, h⟩ := Ran.bind h
  obtain ⟨grew₂, mr⟩ := name_means h₂ (Means.bin mt (hd.grow grew₁))
  rw [mod_eval nz, umod_eq nz] at mr
  have mq₀ : Means c ρ bs₂ g₂ (.bin .div top' d) (BitVec.ofNat 256 (x0.toNat / dw.toNat)) := by
    have := Means.bin (op := .div) (mt.grow grew₂) ((hd.grow grew₁).grow grew₂)
    rw [div_eval nz, udiv_eq] at this
    exact this
  have v0 : value [x0] = x0.toNat := by simp [value]
  split at h
  · next empty =>
    obtain ⟨hq, rfl, rfl⟩ := Ran.pure h
    cases hq
    have : rest = [] := List.isEmpty_iff.1 empty
    subst this
    have : xr = [] := List.length_eq_zero_iff.1 mrest.length.symm
    subst this
    refine ⟨grew₁.trans grew₂, by rw [v0]; exact mr, fun _ => ?_⟩
    rw [v0]
    refine MeansAll.cons.2 ⟨?_, MeansAll.nil c ρ _ _⟩
    simpa [Limbs.ofNat] using mq₀
  · obtain ⟨base, bs₃, g₃, h₃, h⟩ := Ran.bind h
    obtain ⟨grew₃, mb⟩ := wrapped_means h₃ ((hd.grow grew₁).grow grew₂) nz
    have md₃ := (hd.grow grew₁).grow (grew₂.trans grew₃)
    have mr₃ := mr.grow grew₃
    have len : rest.length = xr.length := mrest.length
    let V : Nat → Nat := fun i => value (x0 :: xr.take i)
    have V0 : V 0 = x0.toNat := by simp [V, value]
    have Vs : ∀ i (hi : i < rest.length), V (i + 1) = V i * 2 ^ 256 + xr[i].toNat :=
      fun i hi => value_take_succ x0 xr i (len ▸ hi)
    have Vend : V rest.length = value (x0 :: xr) := by simp only [V, len, List.take_length]
    have ml : ∀ i (hi : i < rest.length), Means c ρ bs₃ g₃ rest[i] xr[i] := fun i hi =>
      ((mrest.getElem i hi).grow grew₁).grow (grew₂.trans grew₃)
    cases quotient with
    | false =>
      simp only [pure_bind, Bool.false_eq_true, ite_false] at h
      obtain ⟨s, bs₄, g₄, h₄, h⟩ := Ran.bind h
      obtain ⟨hq, rfl, rfl⟩ := Ran.pure h
      cases hq
      have loop := Ran.forIn rest _
        (fun i s bs g => Grew bs₃ g₃ bs g ∧
          Means c ρ bs g s.1 (BitVec.ofNat 256 (V i % dw.toNat)))
        (by
          intro i hi s bs g res bs' g' ⟨grew, mr⟩ ran
          obtain ⟨low', bs₁, g₁, h₁, ran⟩ := Ran.bind ran
          obtain ⟨rem, bs₂, g₂, h₂, ran⟩ := Ran.bind ran
          obtain ⟨rfl, rfl, rfl⟩ := Ran.pure ran
          obtain ⟨gl, gr, -, mrem⟩ := byWord_turn h₁ h₂ (mb.grow grew) (md₃.grow grew) mr
            ((ml i hi).grow grew) nz
          refine ⟨_, rfl, grew.trans (gl.trans gr), ?_⟩
          rw [Vs i hi, (long_step _ _ _ pos).2]
          exact mrem)
        ⟨Grew.refl _ _, by rw [V0]; exact mr₃⟩ h₄
      obtain ⟨grew₄, mr₄⟩ := loop
      rw [Vend] at mr₄
      exact ⟨grew₁.trans (grew₂.trans (grew₃.trans grew₄)), mr₄, fun h => nomatch h⟩
    | true =>
      simp only [map_eq_pure_bind, bind_assoc, pure_bind, ite_true] at h
      obtain ⟨ex, bs₄, g₄, h₄, h⟩ := Ran.bind h
      obtain ⟨grew₄, tw, fl, inv, mt, mf, mi, sh⟩ :=
        exact_means h₄ md₃ nz
      obtain ⟨s, bs₅, g₅, h₅, h⟩ := Ran.bind h
      obtain ⟨hq, rfl, rfl⟩ := Ran.pure h
      cases hq
      have loop := Ran.forIn rest _
        (fun i s bs g => Grew bs₄ g₄ bs g ∧
          Means c ρ bs g s.1 (BitVec.ofNat 256 (V i % dw.toNat)) ∧
          MeansAll c ρ bs g s.2 (Limbs.ofNat (i + 1) (V i / dw.toNat)))
        (by
          intro i hi s bs g res bs' g' ⟨grew, mr, mq⟩ ran
          obtain ⟨low', bs₁, g₁, h₁, ran⟩ := Ran.bind ran
          obtain ⟨rem, bs₂, g₂, h₂, ran⟩ := Ran.bind ran
          obtain ⟨q, bs₆, g₆, h₆, ran⟩ := Ran.bind ran
          obtain ⟨rfl, rfl, rfl⟩ := Ran.pure ran
          have g₄' := grew₄.trans grew
          obtain ⟨gl, gr, ml', mrem⟩ := byWord_turn h₁ h₂ (mb.grow g₄') (md₃.grow g₄') mr
            ((ml i hi).grow g₄') nz
          have rlt : V i % dw.toNat < dw.toNat := Nat.mod_lt _ pos
          have same := toNat_ofNat_mod pos (V i)
          have g' := gl.trans gr
          obtain ⟨gq, mq'⟩ := step_means h₆ ((mt.grow grew).grow g') ((mf.grow grew).grow g')
            ((mi.grow grew).grow g') sh (mr.grow g') (ml'.grow gr)
            (by rw [same]; exact mrem) (by rw [same]; exact rlt)
          refine ⟨_, rfl, grew.trans (g'.trans gq), ?_, ?_⟩
          · rw [Vs i hi, (long_step _ _ _ pos).2]
            exact mrem.grow gq
          · rw [Vs i hi, (long_step _ _ _ pos).1, ofNat_snoc _ _ _
              (digit_lt rlt (xr[i]'(len ▸ hi)).isLt)]
            rw [same] at mq'
            exact MeansAll.append ((mq.grow g').grow gq)
              (MeansAll.cons.2 ⟨mq', MeansAll.nil c ρ _ _⟩))
        ⟨Grew.refl _ _, by rw [V0]; exact mr₃.grow grew₄,
          by
            rw [V0]
            refine MeansAll.cons.2 ⟨?_, MeansAll.nil c ρ _ _⟩
            simpa [Limbs.ofNat] using (mq₀.grow grew₃).grow grew₄⟩ h₅
      obtain ⟨grew₅, mr₅, mq₅⟩ := loop
      rw [Vend] at mr₅ mq₅
      refine ⟨grew₁.trans (grew₂.trans (grew₃.trans (grew₄.trans grew₅))), mr₅, fun _ => ?_⟩
      rw [List.length_cons, ← len]
      exact mq₅

end

end Omegyu.Compile.Wide
