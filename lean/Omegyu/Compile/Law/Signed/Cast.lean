import Omegyu.Compile.Law.Signed.Checked
import Omegyu.Compile.Law.Signed.Leaves

/-!
# Conversions modulo the width

A conversion reads the low word of its operand's leaves, which is the
integer modulo a word (`low_source`).  To an unsigned type it masks that
word (`mask_value`), to a signed one it sign-extends it (`extended_value`),
and to a wide one it puts zero or sign limbs above it, or keeps the low
limbs of a wider integer.  Where the target holds every source value the
code keeps the word as it is.
-/

namespace Omegyu.Compile.Signed

open Wide (Reads Continues Lands Grows value)

theorem pow_pos' (m : Nat) : (0 : Int) < ((2 ^ m : Nat) : Int) := by
  exact_mod_cast Nat.two_pow_pos m

private theorem pow_dvd {m : Nat} (h : m ≤ 256) :
    ((2 ^ m : Nat) : Int) ∣ ((2 ^ 256 : Nat) : Int) :=
  Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow 2 h)

/-- The low word of an integer's leaves is the integer modulo a word. -/
theorem low_source {a : Ty} (s : Integer a) (x : a.denote) {ws : List Ir.Expr} {c : Ir.Context}
    {ρ : Ir.Vars} (hx : ws.map (·.eval c ρ) = Ty.encode a x) :
    (((low ws).eval c ρ).toNat : Int) = s.toInt x % ((2 ^ 256 : Nat) : Int) := by
  rw [low_eval, hx]
  cases s with
  | uint n =>
    show ((x.setWidth 256).toNat : Int) = (x.toNat : Int) % _
    rw [BitVec.toNat_setWidth, Int.natCast_emod]
  | int n =>
    show ((BitVec.ofInt 256 x.toInt).toNat : Int) = x.toInt % _
    rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt (pow_pos' _)))]
  | wide j =>
    obtain ⟨length, number⟩ := (Wide.encode_wide x).1 rfl
    have nonempty : Ty.encode (.wide j) x ≠ [] := fun h => by
      rw [h] at length
      exact Nat.succ_ne_zero _ length.symm
    rw [last_toNat nonempty, number, Int.natCast_emod]
    rfl

/-- The low word of an integer's leaves has the integer reduced into the
range of a word. -/
theorem low_toInt {a : Ty} (s : Integer a) (x : a.denote) {ws : List Ir.Expr} {c : Ir.Context}
    {ρ : Ir.Vars} (hx : ws.map (·.eval c ρ) = Ty.encode a x) :
    ((low ws).eval c ρ).toInt = (s.toInt x).bmod (2 ^ 256) := by
  rw [BitVec.toInt_eq_toNat_bmod, low_source s x hx, Int.emod_bmod]

/-- A word masked to `m` bits is the word of the integer in `m` unsigned
bits. -/
theorem mask_value (m : Fin 257) (e : Ir.Expr) {c : Ir.Context} {ρ : Ir.Vars} {i : Int}
    (hW : ((e.eval c ρ).toNat : Int) = i % ((2 ^ 256 : Nat) : Int)) :
    (mask m.val e).eval c ρ = (BitVec.ofInt m.val i).setWidth 256 := by
  apply BitVec.eq_of_toNat_eq
  rw [mask_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  apply Int.ofNat_inj.1
  have le : 2 ^ m.val ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (width m)
  have nn := Int.emod_nonneg i (Int.ne_of_gt (pow_pos' m.val))
  have lt := Int.emod_lt_of_pos i (pow_pos' m.val)
  rw [Int.natCast_emod, hW, Int.emod_emod_of_dvd _ (pow_dvd (width m)), Int.natCast_emod,
    Int.toNat_of_nonneg nn, Int.emod_eq_of_lt nn (by omega)]

/-- A word sign-extended from `m` bits is the word of the integer in `m`
signed bits. -/
theorem extended_value (m : Fin 257) (e : Ir.Expr) {c : Ir.Context} {ρ : Ir.Vars} {i : Int}
    (hW : (e.eval c ρ).toInt = i.bmod (2 ^ 256)) :
    (signExtended m.val e).eval c ρ = (BitVec.ofInt m.val i).signExtend 256 := by
  apply BitVec.toInt_inj.1
  rw [signExtended_eval, toInt_extended _ (width m), hW,
    Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 (width m)), toInt_extend _ (width m),
    BitVec.toInt_ofInt]

/-- Zero limbs above others leave their number. -/
theorem value_zeros (r : Nat) (vs : List U256) : value (List.replicate r 0 ++ vs) = value vs := by
  rw [Wide.value_append, Wide.value_replicate_zero, Nat.zero_mul, Nat.zero_add]

/-- The leaves of zero literals. -/
private theorem zeros_eval (r : Nat) (c : Ir.Context) (ρ : Ir.Vars) :
    (List.replicate r (lit 0)).map (·.eval c ρ) = List.replicate r 0 := by
  rw [List.map_replicate]
  rfl

private theorem zeros_reads {n r : Nat} : ∀ e ∈ List.replicate r (lit 0), Reads n e := by
  intro e he
  rw [List.eq_of_mem_replicate he]
  exact Reads.lit _ _

/-- The word of a value of a wide type of the integer `i`, from its
limbs. -/
private theorem wide_value {k : Nat} {vs : List U256} {i : Nat} (length : vs.length = k + 2)
    (number : value vs = i) (fits : i < 2 ^ (256 * (k + 2))) :
    vs = Ty.encode (.wide k) ((Integer.wide k).ofInt i) := by
  refine (Wide.encode_wide _).2 ⟨length, ?_⟩
  show value vs = (BitVec.ofInt (256 * (k + 2)) (i : Int)).toNat
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, number]

/-- The sign of a word, shifted into all its bits. -/
private theorem sign_word (W : U256) :
    (W.sshiftRight 255 = 0 ∧ 0 ≤ W.toInt) ∨ (W.sshiftRight 255 = ~~~0 ∧ W.toInt < 0) := by
  have lo := BitVec.le_toInt W
  have hi := BitVec.toInt_lt (x := W)
  have shifted : (W.sshiftRight 255).toInt = W.toInt / ((2 ^ 255 : Nat) : Int) := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  by_cases neg : W.toInt < 0
  · refine .inr ⟨BitVec.toInt_inj.1 ?_, neg⟩
    rw [shifted, not_zero_toInt]
    exact ((Int.ediv_emod_unique (r := W.toInt + ((2 ^ 255 : Nat) : Int)) (q := -1)
      (by omega)).2 ⟨by omega, by omega, by omega⟩).1
  · refine .inl ⟨BitVec.toInt_inj.1 ?_, by omega⟩
    rw [shifted, zero_toInt]
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- Limbs of all ones make the greatest number of their width. -/
private theorem value_ones (r : Nat) :
    value (List.replicate r (~~~0 : U256)) = 2 ^ (256 * r) - 1 := by
  have := value_not (List.replicate r 0)
  rw [List.map_replicate, Wide.value_replicate_zero, List.length_replicate] at this
  exact this

/-- A conversion modulo the width of the target, for every pair of integer
types. -/
theorem cast_lands {a b : Ty} (s : Integer a) (t : Integer b) (x : a.denote)
    {ws : List Ir.Expr} {use : Use} {g g' : Lowering} {code : Ir.Code}
    (built : (cast s t ws use).run g = .ok (code, g'))
    (reads : ∀ e ∈ ws, Reads g.nextVar e) (c : Ir.Context) (sc : Ir.Scope) (m : Ir.Machine)
    (hx : ws.map (·.eval c sc.vars) = Ty.encode a x) :
    Lands use id g g' code c sc m ((UnOp.cast s t).eval x) := by
  have source := low_source s x hx
  have word := low_toInt s x hx
  have rlow := low_reads reads
  show Lands _ _ _ _ _ _ _ _ (pure (t.ofInt (s.toInt x)))
  cases t with
  | uint mt =>
    -- Every source masks its low word, or keeps it where it already fits.
    have value : [(mask mt.val (low ws)).eval c sc.vars] =
        Ty.encode (.uint mt) ((Integer.uint mt).ofInt (s.toInt x)) := by
      rw [mask_value mt _ source]
      rfl
    cases s with
    | uint n =>
      simp only [cast] at built
      simp only [Integer.toInt] at source
      refine Lands.of_ok rfl (Continues.here built ?_ ?_)
      · intro e he
        simp only [id, List.mem_singleton] at he
        subst he
        split
        · exact mask_reads rlow
        · exact rlow
      · split
        · exact value
        · next big =>
          show [(low ws).eval c sc.vars] = _
          rw [← value]
          congr 1
          apply BitVec.eq_of_toNat_eq
          rw [mask_toNat, Nat.mod_eq_of_lt]
          have fits : x.toNat < 2 ^ mt.val :=
            Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
          have low : ((low ws).eval c sc.vars).toNat = x.toNat % 2 ^ 256 := by
            apply Int.ofNat_inj.1
            rw [source, Int.natCast_emod]
          have : x.toNat % 2 ^ 256 ≤ x.toNat := Nat.mod_le _ _
          omega
    | int n | wide j =>
      simp only [cast] at built
      refine Lands.of_ok rfl (Continues.here built ?_ value)
      intro e he
      simp only [id, List.mem_singleton] at he
      subst he
      exact mask_reads rlow
  | int mt =>
    have value : [(signExtended mt.val (low ws)).eval c sc.vars] =
        Ty.encode (.int mt) ((Integer.int mt).ofInt (s.toInt x)) := by
      rw [extended_value mt _ word]
      rfl
    have reads' : ∀ e ∈ id [signExtended mt.val (low ws)], Reads g.nextVar e := by
      intro e he
      simp only [id, List.mem_singleton] at he
      subst he
      exact signExtended_reads rlow
    -- Where the target holds the integer, the low word is already its word.
    have kept : (Integer.int mt).holds (s.toInt x) = true →
        [(low ws).eval c sc.vars] =
          Ty.encode (.int mt) ((Integer.int mt).ofInt (s.toInt x)) := by
      intro holds
      have range := (holds_word (n := ⟨256, by decide⟩) rfl _).1 (holds_mono (width mt) holds)
      show [_] = [(BitVec.ofInt mt.val (s.toInt x)).signExtend 256]
      rw [word_of_toInt (word.trans (bmod_word range.1 range.2)) holds]
    have reads'' : ∀ e ∈ id [low ws], Reads g.nextVar e := by
      intro e he
      simp only [id, List.mem_singleton] at he
      subst he
      exact rlow
    cases s with
    | uint n =>
      simp only [cast] at built
      split at built
      · next small =>
        refine Lands.of_ok rfl (Continues.here built reads'' (kept ?_))
        have pos : 0 < mt.val := by omega
        rw [Integer.holds_int mt _ pos]
        have : 2 ^ n.val ≤ 2 ^ (mt.val - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have : ((2 ^ n.val : Nat) : Int) ≤ ((2 ^ (mt.val - 1) : Nat) : Int) := by
          exact_mod_cast this
        have lt := x.isLt
        have : (x.toNat : Int) < ((2 ^ n.val : Nat) : Int) := by exact_mod_cast lt
        simp only [Int.natCast_pow, Int.cast_ofNat_Int] at *
        show -2 ^ (mt.val - 1) ≤ (x.toNat : Int) ∧ (x.toNat : Int) < 2 ^ (mt.val - 1)
        omega
      · exact Lands.of_ok rfl (Continues.here built reads' value)
    | int n =>
      simp only [cast] at built
      split at built
      · next small =>
        exact Lands.of_ok rfl (Continues.here built reads''
          (kept (holds_mono small (holds_toInt x))))
      · exact Lands.of_ok rfl (Continues.here built reads' value)
    | wide j =>
      simp only [cast] at built
      exact Lands.of_ok rfl (Continues.here built reads' value)
  | wide k =>
    cases s with
    | uint n =>
      simp only [cast] at built
      simp only [Integer.toInt] at source
      refine Lands.of_ok rfl (Continues.here built ?_ ?_)
      · intro e he
        simp only [id, List.mem_append, List.mem_singleton] at he
        rcases he with he | he
        · exact zeros_reads e he
        · subst he
          exact rlow
      · have low : ((low ws).eval c sc.vars).toNat = x.toNat := by
          apply Int.ofNat_inj.1
          rw [source, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by
            have := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (width n))
            exact_mod_cast this)]
        refine wide_value ?_ ?_ ?_
        · simp
        · rw [id, List.map_append, zeros_eval, value_zeros, List.map_cons, List.map_nil,
            value_single, low]
        · exact Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    | int n =>
      simp only [cast] at built
      simp only [Integer.toInt] at source word
      have bx := toInt_bounds x (k := 255) (width n)
      have same : ((low ws).eval c sc.vars).toInt = x.toInt := word.trans (bmod_word bx.1 bx.2)
      refine Lands.of_ok rfl (Continues.chain (Wide.named_continues built rlow c sc m) ?_)
      intro w g₁ k₁ g₂ ρ _ hk _ rw' agree hw
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hw
      refine Continues.chain (Wide.named_continues hk
        (Reads.bin.2 ⟨Reads.lit _ _, rw' w (.head _)⟩) c { sc with vars := ρ } m) ?_
      intro sign g₃ k₃ g₄ ρ' grows' hk' _ rsign agree' hsign
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsign
      refine Continues.here hk' ?_ ?_
      · intro e he
        simp only [id, List.mem_append, List.mem_singleton] at he
        rcases he with he | he
        · rw [List.eq_of_mem_replicate he]
          exact rsign sign (.head _)
        · subst he
          exact (rw' _ (.head _)).mono grows'.1
      · have hw' : w.eval c ρ' = (low ws).eval c sc.vars :=
          ((rw' w (.head _)).eval c agree').trans hw
        have hs : sign.eval c ρ' = ((low ws).eval c sc.vars).sshiftRight 255 := by
          rw [hsign]
          show Ir.Op2.eval .sar (BitVec.ofNat 256 255) (w.eval c ρ) = _
          rw [hw]
          rfl
        rw [id, List.map_append, List.map_replicate, List.map_cons, List.map_nil, hw', hs]
        generalize (low ws).eval c sc.vars = W at *
        refine (Wide.encode_wide _).2 ⟨by simp, ?_⟩
        show _ = (BitVec.ofInt (256 * (k + 2)) x.toInt).toNat
        rw [Wide.value_append, value_single, List.length_singleton, Nat.mul_one,
          BitVec.toNat_ofInt]
        have total : 2 ^ (256 * (k + 2)) = 2 ^ (256 * (k + 1)) * 2 ^ 256 :=
          Wide.pow_succ_width (k + 1)
        have one : 1 ≤ 2 ^ (256 * (k + 1)) := Nat.one_le_two_pow
        have hW : (W.toNat : Int) = x.toInt % ((2 ^ 256 : Nat) : Int) := source
        rcases sign_word W with ⟨zero, nonneg⟩ | ⟨ones, neg⟩
        · rw [zero, Wide.value_replicate_zero]
          rw [same] at nonneg
          rw [Int.emod_eq_of_lt nonneg (by omega)] at hW
          rw [Int.emod_eq_of_lt nonneg (by omega)]
          omega
        · rw [ones, value_ones]
          rw [same] at neg
          have m1 : x.toInt % ((2 ^ 256 : Nat) : Int) = x.toInt + ((2 ^ 256 : Nat) : Int) :=
            ((Int.ediv_emod_unique (q := -1) (pow_pos' 256)).2 ⟨by omega, by omega, by omega⟩).2
          have m2 : x.toInt % ((2 ^ (256 * (k + 2)) : Nat) : Int) =
              x.toInt + ((2 ^ (256 * (k + 2)) : Nat) : Int) :=
            ((Int.ediv_emod_unique (q := -1) (pow_pos' _)).2 ⟨by omega, by omega, by omega⟩).2
          rw [m1] at hW
          rw [m2]
          omega
    | wide j =>
      simp only [cast] at built
      obtain ⟨length, number⟩ := (Wide.encode_wide x).1 hx
      refine Lands.of_ok rfl (Continues.here built ?_ ?_)
      · intro e he
        simp only [id] at he
        split at he
        · rcases List.mem_append.1 he with he | he
          · exact zeros_reads e he
          · exact reads e he
        · exact reads e (List.mem_of_mem_drop he)
      · simp only [id]
        split
        · next le =>
          rw [List.map_append, zeros_eval]
          refine wide_value ?_ ?_ ?_
          · rw [List.length_append, List.length_replicate, length]
            omega
          · rw [value_zeros, number]
          · exact Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
        · next gt =>
          rw [List.map_drop]
          refine (Wide.encode_wide _).2 ⟨?_, ?_⟩
          · rw [List.length_drop, length]
            omega
          · show _ = (BitVec.ofInt (256 * (k + 2)) (x.toNat : Int)).toNat
            rw [value_drop, number, length, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
              show j + 2 - (j - k) = k + 2 by omega]

end Omegyu.Compile.Signed
