import Omegyu.Compile.Law.Signed.Cast

/-!
# Checked conversions

A checked conversion names its operand's leaves and panics with `0x11`
where a test of them is not zero (`guarded_lands`), or gives the leaves on
unchecked where the target holds every source value (`free_lands`).  Each
test compares the low word unsigned with the target's greatest value, the
high limbs with zero, or the low word with its sign extension; a negative
word is above every bound below 256 bits.
-/

namespace Omegyu.Compile.Signed

open Wide (Reads Continues Lands Grows value)

/-- Leaves given on unchecked land as a value the target holds. -/
theorem free_lands {b : Ty} (t : Integer b) {i : Int} {L : List Ir.Expr} {use : Use}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {sc : Ir.Scope} {m : Ir.Machine}
    {res : Except Failure b.denote} (built : (use L).run g = .ok (code, g'))
    (reads : ∀ e ∈ L, Reads g.nextVar e) (holds : t.holds i = true)
    (value : L.map (·.eval c sc.vars) = Ty.encode b (t.ofInt i)) (hres : t.exact i = res) :
    Lands use id g g' code c sc m res := by
  subst hres
  unfold Integer.exact
  rw [ite_eq_left holds]
  exact Lands.of_ok rfl (Continues.here built reads value)

/-- Leaves given on where a test is zero, and a panic where it is not, land
as `Integer.exact` when the test is zero exactly where the target holds the
integer. -/
theorem guarded_lands {b : Ty} (t : Integer b) {i : Int} {bad : Ir.Expr} {L : List Ir.Expr}
    {use : Use} {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {sc : Ir.Scope}
    {m : Ir.Machine} {res : Except Failure b.denote}
    (built : (do
        let k ← use L
        pure (Ir.Code.branch bad (.panic 0x11) k) : LowerM Ir.Code).run g = .ok (code, g'))
    (reads : ∀ e ∈ L, Reads g.nextVar e) (test : bad.eval c sc.vars = 0 ↔ t.holds i = true)
    (value : t.holds i = true → L.map (·.eval c sc.vars) = Ty.encode b (t.ofInt i))
    (hres : t.exact i = res) : Lands use id g g' code c sc m res := by
  obtain ⟨k, g₁, hk, hc⟩ := Wide.bind_ok built
  obtain ⟨rfl, rfl⟩ := Wide.pure_ok hc
  subst hres
  unfold Integer.exact
  split
  · next holds =>
    exact Lands.of_ok rfl (continues_congr ((run_check c _ m _ _ _).trans
      (ite_eq_left (test.2 holds))) (Continues.here hk reads (value holds)))
  · next holds =>
    exact lands_panic ((run_check c _ m _ _ _).trans (ite_eq_right fun h => holds (test.1 h)))

theorem holds_uint (m : Fin 257) (i : Int) :
    (Integer.uint m).holds i = true ↔ 0 ≤ i ∧ i < ((2 ^ m.val : Nat) : Int) := by
  simp [Integer.holds]

theorem holds_wide (k : Nat) (i : Int) :
    (Integer.wide k).holds i = true ↔ 0 ≤ i ∧ i < ((2 ^ (256 * (k + 2)) : Nat) : Int) := by
  simp [Integer.holds]

/-- A signed type holds a natural number exactly when it is at most the
greatest value of the type. -/
theorem holds_greatest (m : Fin 257) (v : Nat) (c : Ir.Context) (ρ : Ir.Vars) :
    (Integer.int m).holds (v : Int) = true ↔ v ≤ ((greatest m.val).eval c ρ).toNat := by
  rcases greatest_toNat m.val (width m) c ρ with value | ⟨zero, value⟩
  · by_cases zero : m.val = 0
    · have : (2 : Int) ^ m.val = 1 := by rw [zero]; rfl
      rw [value, zero]
      simp only [Integer.holds, decide_eq_true_eq, this]
      omega
    · rw [value, Integer.holds_int m _ (by omega)]
      have : ((2 ^ (m.val - 1) : Nat) : Int) = (2 : Int) ^ (m.val - 1) := by simp
      have := Nat.two_pow_pos (m.val - 1)
      omega
  · have : (2 : Int) ^ m.val = 1 := by rw [zero]; rfl
    rw [value, show (0 : U256).toNat = 0 from rfl]
    simp only [Integer.holds, decide_eq_true_eq, this]
    omega

/-- A word of an integer below `2 ^ m` from 0 is the word of its value in
`m` unsigned bits. -/
theorem fits_value (m : Fin 257) {W : U256} {i : Int}
    (hW : (W.toNat : Int) = i % ((2 ^ 256 : Nat) : Int)) (lo : 0 ≤ i)
    (hi : i < ((2 ^ m.val : Nat) : Int)) : W = (BitVec.ofInt m.val i).setWidth 256 := by
  have le : ((2 ^ m.val : Nat) : Int) ≤ ((2 ^ 256 : Nat) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (width m)
  have same : (W.toNat : Int) = i := by rw [hW, Int.emod_eq_of_lt lo (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, Int.emod_eq_of_lt lo hi]
  apply Int.ofNat_inj.1
  rw [same, Int.natCast_emod, Int.toNat_of_nonneg lo, Int.emod_eq_of_lt lo (by omega)]

/-- A word of a natural number below `2 ^ 255` has that integer. -/
theorem toInt_small {W : U256} {i : Int} (hW : (W.toNat : Int) = i % ((2 ^ 256 : Nat) : Int))
    (lo : 0 ≤ i) (hi : i < 2 ^ 255) : W.toInt = i := by
  rw [BitVec.toInt_eq_toNat_bmod, hW, Int.emod_bmod]
  exact bmod_word (by omega) hi

/-- `anyOf` is zero exactly when the limbs of its words make zero. -/
theorem anyOf_value (es : List Ir.Expr) (c : Ir.Context) (ρ : Ir.Vars) :
    (Wide.anyOf es).eval c ρ = 0 ↔ value (es.map (·.eval c ρ)) = 0 := by
  rw [Wide.anyOf_eval, Wide.value_eq_zero, List.forall_mem_map]

/-- The leaves of a wide integer split at its low word. -/
private theorem wide_split {j : Nat} (x : (Ty.wide j).denote) {vs : List Ir.Expr}
    {c : Ir.Context} {ρ : Ir.Vars} (hx : vs.map (·.eval c ρ) = Ty.encode (.wide j) x) :
    x.toNat = value ((vs.dropLast).map (·.eval c ρ)) * 2 ^ 256 + ((low vs).eval c ρ).toNat := by
  obtain ⟨length, number⟩ := (Wide.encode_wide x).1 hx
  have nonempty : vs.map (·.eval c ρ) ≠ [] := fun h => by
    rw [h] at length
    exact Nat.succ_ne_zero _ length.symm
  rw [← number, value_split nonempty, low_eval, List.map_dropLast]

private theorem dropLast_reads {n : Nat} {vs : List Ir.Expr} (h : ∀ e ∈ vs, Reads n e) :
    Reads n (Wide.anyOf vs.dropLast) :=
  Wide.anyOf_reads _ fun e he => h e (List.dropLast_subset vs he)

/-- An optional test is absent only where its condition holds. -/
private theorem test_none {C : Prop} [Decidable C] {e : Ir.Expr}
    (h : (if C then none else some e) = none) : C := by
  split at h
  · assumption
  · cases h

/-- An optional test is present only where its condition fails, and is the
test given. -/
private theorem test_some {C : Prop} [Decidable C] {e b : Ir.Expr}
    (h : (if C then none else some e) = some b) : ¬C ∧ e = b := by
  split at h
  · cases h
  · exact ⟨by assumption, Option.some.inj h⟩

private theorem single_reads {n : Nat} {e : Ir.Expr} (h : Reads n e) :
    ∀ e' ∈ id [e], Reads n e' := by
  intro e' he
  simp only [id, List.mem_singleton] at he
  subst he
  exact h

/-- A checked conversion, for every pair of integer types: it panics with
`0x11` exactly where the target does not hold the integer. -/
theorem fit_lands {a b : Ty} (s : Integer a) (t : Integer b) (x : a.denote)
    {ws : List Ir.Expr} {use : Use} {g g' : Lowering} {code : Ir.Code}
    (built : (fit s t ws use).run g = .ok (code, g'))
    (reads : ∀ e ∈ ws, Reads g.nextVar e) (c : Ir.Context) (sc : Ir.Scope) (m : Ir.Machine)
    (hx : ws.map (·.eval c sc.vars) = Ty.encode a x) :
    Lands use id g g' code c sc m ((UnOp.fit s t).eval x) := by
  generalize hres : (UnOp.fit s t).eval x = res
  have hres' : t.exact (s.toInt x) = res := hres
  clear hres
  unfold fit at built
  refine Continues.lands (Wide.namedAll_continues ws built reads c sc m) ?_
  intro vs g₁ k g₂ ρ _ hk _ rvs _ hvs
  replace hx : vs.map (·.eval c ρ) = Ty.encode a x := hvs.trans hx
  clear hvs
  have source := low_source s x hx
  have word := low_toInt s x hx
  have rlow := low_reads (n := g₁.nextVar) rvs
  generalize hW : (low vs).eval c ρ = W at source word
  cases t with
  | uint mt =>
    cases s with
    | uint n =>
      simp only at hk
      simp only [Integer.toInt] at source hres'
      have lt : (x.toNat : Int) < ((2 ^ n.val : Nat) : Int) := by exact_mod_cast x.isLt
      split at hk
      · next _ heq =>
        have le := test_none heq
        have mono : ((2 ^ n.val : Nat) : Int) ≤ ((2 ^ mt.val : Nat) : Int) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) le
        have holds : (Integer.uint mt).holds x.toNat = true :=
          (holds_uint mt _).2 ⟨Int.natCast_nonneg _, by omega⟩
        refine free_lands _ hk (single_reads rlow) holds ?_ hres'
        show [(low vs).eval c ρ] = [_]
        rw [hW, fits_value mt source (Int.natCast_nonneg _) ((holds_uint mt _).1 holds).2]
        rfl
      · next _ bad heq =>
        obtain ⟨_, rfl⟩ := test_some heq
        refine guarded_lands _ hk (single_reads rlow) ?_ ?_ hres'
        · have small : 2 ^ mt.val - 1 < 2 ^ 256 := by
            have := Nat.pow_le_pow_right (n := 2) (by decide) (width mt)
            omega
          rw [above_eval, Wide.lit_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, hW,
            holds_uint]
          have : (W.toNat : Int) = x.toNat := by
            rw [source, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by
              have : ((2 ^ n.val : Nat) : Int) ≤ ((2 ^ 256 : Nat) : Int) := by
                exact_mod_cast Nat.pow_le_pow_right (by decide) (width n)
              omega)]
          have pos := Nat.two_pow_pos mt.val
          omega
        · intro holds
          show [(low vs).eval c ρ] = [_]
          rw [hW, fits_value mt source (Int.natCast_nonneg _) ((holds_uint mt _).1 holds).2]
          rfl
    | int n =>
      simp only at hk
      simp only [Integer.toInt] at source word hres'
      have bx := toInt_bounds x (k := 255) (width n)
      refine guarded_lands _ hk (single_reads rlow) ?_ ?_ hres'
      · rw [holds_uint]
        split
        · next small =>
          have lit : (2 ^ mt.val - 1) < 2 ^ 256 := by
            have := Nat.pow_lt_pow_right (a := 2) (by decide) small
            omega
          have le255 : ((2 ^ mt.val : Nat) : Int) ≤ 2 ^ 255 := by
            have : 2 ^ mt.val ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
            exact_mod_cast this
          rw [above_eval, Wide.lit_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lit, hW]
          have pos := Nat.two_pow_pos mt.val
          have : ((2 ^ mt.val - 1 : Nat) : Int) = ((2 ^ mt.val : Nat) : Int) - 1 := by omega
          by_cases neg : x.toInt < 0
          · have m1 : x.toInt % ((2 ^ 256 : Nat) : Int) = x.toInt + ((2 ^ 256 : Nat) : Int) :=
              ((Int.ediv_emod_unique (q := -1) (pow_pos' 256)).2
                ⟨by omega, by omega, by omega⟩).2
            rw [m1] at source
            omega
          · rw [Int.emod_eq_of_lt (by omega) (by omega)] at source
            omega
        · next big =>
          have full : mt.val = 256 := by omega
          show Ir.ofBool (((low vs).eval c ρ).slt 0) = 0 ↔ _
          rw [hW, Wide.ofBool_eq_zero, slt_toInt, decide_eq_false_iff_not, zero_toInt, word,
            bmod_word bx.1 bx.2, full]
          omega
      · intro holds
        show [(low vs).eval c ρ] = [_]
        have range := (holds_uint mt _).1 holds
        rw [hW, fits_value mt source range.1 range.2]
        rfl
    | wide j =>
      simp only at hk
      simp only [Integer.toInt] at source hres'
      have split := wide_split x hx
      rw [hW] at split
      have hL : (W.toNat : Int) = x.toNat % ((2 ^ 256 : Nat) : Int) := source
      refine guarded_lands _ hk (single_reads rlow) ?_ ?_ hres'
      · rw [holds_uint]
        have high := anyOf_value vs.dropLast c ρ
        have wlt := W.isLt
        have pm : 2 ^ mt.val ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (width mt)
        have : ((2 ^ mt.val : Nat) : Int) ≤ ((2 ^ 256 : Nat) : Int) := by exact_mod_cast pm
        split
        · next small =>
          have lit : (2 ^ mt.val - 1) < 2 ^ 256 := by
            have := Nat.pow_lt_pow_right (a := 2) (by decide) small
            omega
          show (Wide.anyOf vs.dropLast).eval c ρ ||| (above (low vs) _).eval c ρ = 0 ↔ _
          rw [Wide.or_eq_zero, high, above_eval, Wide.lit_eval, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt lit, hW]
          have pos := Nat.two_pow_pos mt.val
          constructor
          · rintro ⟨zero, le⟩
            rw [zero] at split
            omega
          · rintro ⟨_, lt⟩
            have : value ((vs.dropLast).map (·.eval c ρ)) = 0 := by
              rcases Nat.eq_zero_or_pos (value ((vs.dropLast).map (·.eval c ρ))) with h | h
              · exact h
              · have := Nat.mul_le_mul_right (2 ^ 256) h
                omega
            exact ⟨this, by omega⟩
        · next big =>
          have full : mt.val = 256 := by omega
          rw [high, full]
          constructor
          · intro zero
            rw [zero] at split
            omega
          · rintro ⟨_, lt⟩
            rcases Nat.eq_zero_or_pos (value ((vs.dropLast).map (·.eval c ρ))) with h | h
            · exact h
            · have := Nat.mul_le_mul_right (2 ^ 256) h
              omega
      · intro holds
        show [(low vs).eval c ρ] = [_]
        have range := (holds_uint mt _).1 holds
        rw [hW, fits_value mt source range.1 range.2]
        rfl
  | int mt =>
    -- Where the target holds the integer, the low word is its word.
    have kept : ∀ {i : Int}, W.toInt = i → (Integer.int mt).holds i = true →
        (id [low vs]).map (·.eval c ρ) = Ty.encode (.int mt) ((Integer.int mt).ofInt i) := by
      intro i same holds
      show [(low vs).eval c ρ] = [(BitVec.ofInt mt.val i).signExtend 256]
      rw [hW, word_of_toInt same holds]
    cases s with
    | uint n =>
      simp only at hk
      simp only [Integer.toInt] at source hres'
      have lt : x.toNat < 2 ^ n.val := x.isLt
      have small : ∀ {v : Nat}, v ≤ ((greatest mt.val).eval c ρ).toNat → (v : Int) < 2 ^ 255 := by
        intro v le
        rcases greatest_toNat mt.val (width mt) c ρ with value | ⟨_, value⟩
        · rw [value] at le
          have : 2 ^ (mt.val - 1) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
          have : (v : Int) < ((2 ^ 255 : Nat) : Int) := by
            have := Nat.two_pow_pos (mt.val - 1)
            exact_mod_cast (show v < 2 ^ 255 by omega)
          exact this
        · rw [value] at le
          have : v = 0 := by
            have : (0 : U256).toNat = 0 := rfl
            omega
          rw [this]
          decide
      split at hk
      · next _ heq =>
        have lt' := test_none heq
        have holds : (Integer.int mt).holds x.toNat = true := by
          rw [holds_greatest mt _ c ρ]
          rcases greatest_toNat mt.val (width mt) c ρ with value | ⟨zero, _⟩
          · rw [value]
            have : 2 ^ n.val ≤ 2 ^ (mt.val - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          · omega
        refine free_lands _ hk (single_reads rlow) holds
          (kept (toInt_small source (Int.natCast_nonneg _) (small ((holds_greatest mt _ c ρ).1
            holds))) holds) hres'
      · next _ bad heq =>
        obtain ⟨_, rfl⟩ := test_some heq
        refine guarded_lands _ hk (single_reads rlow) ?_ ?_ hres'
        · have same : W.toNat = x.toNat := by
            apply Int.ofNat_inj.1
            rw [source, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by
              have : 2 ^ n.val ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (width n)
              exact_mod_cast (show x.toNat < 2 ^ 256 by omega))]
          rw [above_eval, hW, holds_greatest mt _ c ρ, same]
        · intro holds
          exact kept (toInt_small source (Int.natCast_nonneg _)
            (small ((holds_greatest mt _ c ρ).1 holds))) holds
    | int n =>
      simp only at hk
      simp only [Integer.toInt] at word hres'
      have bx := toInt_bounds x (k := 255) (width n)
      have same : W.toInt = x.toInt := word.trans (bmod_word bx.1 bx.2)
      split at hk
      · next _ heq =>
        have holds := holds_mono (test_none heq) (holds_toInt x)
        exact free_lands _ hk (single_reads rlow) holds (kept same holds) hres'
      · next _ bad heq =>
        obtain ⟨gt, rfl⟩ := test_some heq
        refine guarded_lands _ hk (single_reads rlow) ?_ (kept same) hres'
        rw [outside_eval (by omega), hW, same]
    | wide j =>
      simp only at hk
      simp only [Integer.toInt] at source hres'
      have split := wide_split x hx
      rw [hW] at split
      have high := anyOf_value vs.dropLast c ρ
      have small : ∀ {v : Nat}, v ≤ ((greatest mt.val).eval c ρ).toNat → v < 2 ^ 255 := by
        intro v le
        rcases greatest_toNat mt.val (width mt) c ρ with value | ⟨_, value⟩
        · rw [value] at le
          have : 2 ^ (mt.val - 1) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
          have := Nat.two_pow_pos (mt.val - 1)
          omega
        · rw [value] at le
          have : (0 : U256).toNat = 0 := rfl
          omega
      refine guarded_lands _ hk (single_reads rlow) ?_ ?_ hres'
      · show (Wide.anyOf vs.dropLast).eval c ρ ||| (above (low vs) _).eval c ρ = 0 ↔ _
        rw [Wide.or_eq_zero, high, above_eval, hW, holds_greatest mt _ c ρ]
        constructor
        · rintro ⟨zero, le⟩
          rw [zero] at split
          omega
        · intro le
          have lt := small le
          have : value ((vs.dropLast).map (·.eval c ρ)) = 0 := by
            rcases Nat.eq_zero_or_pos (value ((vs.dropLast).map (·.eval c ρ))) with h | h
            · exact h
            · have := Nat.mul_le_mul_right (2 ^ 256) h
              omega
          rw [this] at split
          exact ⟨this, by omega⟩
      · intro holds
        have le := (holds_greatest mt _ c ρ).1 holds
        have lt := small le
        refine kept (toInt_small source (Int.natCast_nonneg _) ?_) holds
        exact_mod_cast lt
  | wide k =>
    cases s with
    | uint n =>
      simp only at hk
      simp only [Integer.toInt] at source hres'
      have lt : x.toNat < 2 ^ 256 :=
        Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (width n))
      have big : 2 ^ 256 ≤ 2 ^ (256 * (k + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
      have holds : (Integer.wide k).holds x.toNat = true :=
        (holds_wide k _).2 ⟨Int.natCast_nonneg _, by exact_mod_cast (show x.toNat < _ by omega)⟩
      refine free_lands _ hk ?_ holds ?_ hres'
      · intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | he
        · rw [List.eq_of_mem_replicate he]
          exact Reads.lit _ _
        · subst he
          exact rlow
      · have same : W.toNat = x.toNat := by
          apply Int.ofNat_inj.1
          rw [source, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast lt)]
        rw [List.map_append, List.map_replicate, List.map_cons, List.map_nil, hW]
        refine (Wide.encode_wide _).2 ⟨by simp, ?_⟩
        show _ = (BitVec.ofInt (256 * (k + 2)) (x.toNat : Int)).toNat
        rw [Wide.value_append, value_single, show (lit 0).eval c ρ = 0 from rfl,
          Wide.value_replicate_zero, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
        omega
    | int n =>
      simp only at hk
      simp only [Integer.toInt] at source word hres'
      have bx := toInt_bounds x (k := 255) (width n)
      have same : W.toInt = x.toInt := word.trans (bmod_word bx.1 bx.2)
      have big : ((2 ^ 255 : Nat) : Int) ≤ ((2 ^ (256 * (k + 2)) : Nat) : Int) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
      refine guarded_lands _ hk ?_ ?_ ?_ hres'
      · intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | he
        · rw [List.eq_of_mem_replicate he]
          exact Reads.lit _ _
        · subst he
          exact rlow
      · show Ir.ofBool ((low vs).eval c ρ |>.slt 0) = 0 ↔ _
        rw [hW, Wide.ofBool_eq_zero, slt_toInt, decide_eq_false_iff_not, zero_toInt, same,
          holds_wide]
        omega
      · intro holds
        have nonneg := ((holds_wide k _).1 holds).1
        rw [List.map_append, List.map_replicate, List.map_cons, List.map_nil, hW]
        refine (Wide.encode_wide _).2 ⟨by simp, ?_⟩
        show _ = (BitVec.ofInt (256 * (k + 2)) x.toInt).toNat
        rw [Wide.value_append, value_single, show (lit 0).eval c ρ = 0 from rfl,
          Wide.value_replicate_zero, BitVec.toNat_ofInt, Int.emod_eq_of_lt nonneg (by omega)]
        rw [Int.emod_eq_of_lt nonneg (by omega)] at source
        omega
    | wide j =>
      simp only at hk
      simp only [Integer.toInt] at hres'
      obtain ⟨length, number⟩ := (Wide.encode_wide x).1 hx
      by_cases le : j ≤ k <;> simp only [le, ↓reduceIte] at hk
      · have fits : x.toNat < 2 ^ (256 * (k + 2)) :=
          Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
        have holds : (Integer.wide k).holds x.toNat = true :=
          (holds_wide k _).2 ⟨Int.natCast_nonneg _, by exact_mod_cast fits⟩
        refine free_lands _ hk ?_ holds ?_ hres'
        · intro e he
          rcases List.mem_append.1 he with he | he
          · rw [List.eq_of_mem_replicate he]
            exact Reads.lit _ _
          · exact rvs e he
        · rw [List.map_append, List.map_replicate]
          refine (Wide.encode_wide _).2 ⟨?_, ?_⟩
          · rw [List.length_append, List.length_replicate, length]
            omega
          · show _ = (BitVec.ofInt (256 * (k + 2)) (x.toNat : Int)).toNat
            rw [show (lit 0).eval c ρ = 0 from rfl, value_zeros, number, BitVec.ofInt_natCast,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
      · have parts := Wide.value_append ((vs.map (·.eval c ρ)).take (j - k))
          ((vs.map (·.eval c ρ)).drop (j - k))
        rw [List.take_append_drop, List.length_drop, length, number,
          show j + 2 - (j - k) = k + 2 by omega] at parts
        have rest := value_drop (j - k) (vs.map (·.eval c ρ))
        rw [number, length, show j + 2 - (j - k) = k + 2 by omega] at rest
        have rest_lt := Nat.mod_lt x.toNat (Nat.two_pow_pos (256 * (k + 2)))
        refine guarded_lands _ hk (fun e he => rvs e (List.mem_of_mem_drop he)) ?_ ?_ hres'
        · rw [anyOf_value, List.map_take, holds_wide]
          have : (0 : Int) ≤ x.toNat := Int.natCast_nonneg _
          constructor
          · intro zero
            rw [zero, Nat.zero_mul, Nat.zero_add, rest] at parts
            refine ⟨this, ?_⟩
            have : x.toNat < 2 ^ (256 * (k + 2)) := by omega
            exact_mod_cast this
          · rintro ⟨_, lt⟩
            have lt' : x.toNat < 2 ^ (256 * (k + 2)) := by exact_mod_cast lt
            rcases Nat.eq_zero_or_pos (value ((vs.map (·.eval c ρ)).take (j - k))) with h | h
            · exact h
            · have := Nat.mul_le_mul_right (2 ^ (256 * (k + 2))) h
              omega
        · intro holds
          have lt : x.toNat < 2 ^ (256 * (k + 2)) := by
            exact_mod_cast ((holds_wide k _).1 holds).2
          rw [List.map_drop]
          refine (Wide.encode_wide _).2 ⟨?_, ?_⟩
          · rw [List.length_drop, length]
            omega
          · show _ = (BitVec.ofInt (256 * (k + 2)) (x.toNat : Int)).toNat
            rw [rest, BitVec.ofInt_natCast, BitVec.toNat_ofNat]

end Omegyu.Compile.Signed
