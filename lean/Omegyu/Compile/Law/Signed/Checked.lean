import Omegyu.Compile.Law.Signed.Word

/-!
# Checked operations that test their word result

A checked sum, difference or product that can leave the word names both
operands, binds the word result to a fresh variable and panics where a test
`bad` of the result and the operands is not zero (`checked_lands`).  Each
operation then proves its test right on words alone: zero exactly when the
type holds the exact integer, which is then the result's.  The integers of
words are reduced modulo `2 ^ 256` into the range of a word
(`bmod_word_spec`), which `omega` reasons with.
-/

namespace Omegyu.Compile.Signed

open Wide (Reads Continues Lands Grows)

/-- An integer reduced into the range of a word is in it, and differs from
the integer by a multiple of `2 ^ 256`. -/
theorem bmod_word_spec (i : Int) :
    -2 ^ 255 ≤ i.bmod (2 ^ 256) ∧ i.bmod (2 ^ 256) < 2 ^ 255 ∧
      ∃ k : Int, i.bmod (2 ^ 256) = i + 2 ^ 256 * k := by
  rw [Int.bmod_def]
  split
  · exact ⟨by omega, by omega, -(i / 2 ^ 256), by omega⟩
  · exact ⟨by omega, by omega, -(i / 2 ^ 256) - 1, by omega⟩

/-- An integer in the range of a word is left as it is. -/
theorem bmod_word {i : Int} (lo : -2 ^ 255 ≤ i) (hi : i < 2 ^ 255) : i.bmod (2 ^ 256) = i :=
  Int.bmod_eq_of_le (by omega) (by omega)

/-- The integer of a word is in the range of a word. -/
theorem toInt_word_bounds (W : U256) : -2 ^ 255 ≤ W.toInt ∧ W.toInt < 2 ^ 255 :=
  toInt_bounds W (Nat.le_refl _)

/-- The type of 256 bits holds the integers in the range of a word. -/
theorem holds_word {n : Fin 257} (h : n.val = 256) (i : Int) :
    (Integer.int n).holds i = true ↔ -2 ^ 255 ≤ i ∧ i < 2 ^ 255 := by
  rw [Integer.holds_int n i (by omega), h]

theorem natAbs_tdiv (a b : Int) : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b

/-- Solidity's test of a product of words: with `A` not zero, the quotient
of the wrapped product by `A` is `B` exactly when the product did not wrap,
unless `A` is negative and `B` the least word, where `sdiv` wraps too. -/
theorem mul_divides {A B : Int} (ha : -2 ^ 255 ≤ A ∧ A < 2 ^ 255)
    (hb : -2 ^ 255 ≤ B ∧ B < 2 ^ 255) (nz : A ≠ 0) (least : ¬(A < 0 ∧ B = -2 ^ 255)) :
    (((A * B).bmod (2 ^ 256)).tdiv A).bmod (2 ^ 256) = B ↔
      (A * B).bmod (2 ^ 256) = A * B := by
  constructor
  · intro h
    obtain ⟨rlo, rhi, k, hk⟩ := bmod_word_spec (A * B)
    generalize hR : (A * B).bmod (2 ^ 256) = R at *
    have split := Int.mul_tdiv_add_tmod R A
    have tm : (R.tmod A).natAbs < A.natAbs := by
      rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
    have td := natAbs_tdiv R A
    obtain ⟨qlo, qhi, j, hj⟩ := bmod_word_spec (R.tdiv A)
    generalize hq : R.tdiv A = q at *
    generalize ht : R.tmod A = t at *
    have le : R.natAbs / A.natAbs ≤ R.natAbs := Nat.div_le_self _ _
    by_cases big : q = 2 ^ 255
    · have one : A.natAbs = 1 := by
        rcases Nat.lt_or_ge A.natAbs 2 with lt | two
        · omega
        · have := Nat.div_le_div_left (a := R.natAbs) two (by decide)
          omega
      obtain rfl : A = 1 := by omega
      omega
    · obtain rfl : q = B := by omega
      omega
  · intro h
    rw [h, Int.mul_tdiv_cancel_left B nz]
    exact bmod_word hb.1 hb.2

/-- A quotient rounded toward zero of a dividend in the range of a word is
in it, except the least word divided by -1. -/
theorem div_holds {A B : Int} (ha : -2 ^ 255 ≤ A ∧ A < 2 ^ 255) (nz : B ≠ 0) :
    (-2 ^ 255 ≤ A.tdiv B ∧ A.tdiv B < 2 ^ 255) ↔ ¬(A = -2 ^ 255 ∧ B = -1) := by
  have td := natAbs_tdiv A B
  by_cases one : B.natAbs = 1
  · rcases (show B = 1 ∨ B = -1 by omega) with rfl | rfl
    · rw [Int.tdiv_one]; omega
    · rw [Int.tdiv_neg, Int.tdiv_one]; omega
  · have := Nat.div_le_div_left (a := A.natAbs) (show 2 ≤ B.natAbs by omega) (by decide)
    omega

/-- A quotient rounded toward zero is at most its dividend apart from
zero. -/
theorem tdiv_bounds {A B : Int} {k : Int} (ha : -k ≤ A ∧ A ≤ k) : -k ≤ A.tdiv B ∧ A.tdiv B ≤ k := by
  have td := natAbs_tdiv A B
  have := Nat.div_le_self A.natAbs B.natAbs
  omega

/-- Product bounds of two integers of at most 128 bits. -/
theorem mul_half {A B : Int} (ha : -2 ^ 127 ≤ A ∧ A < 2 ^ 127) (hb : -2 ^ 127 ≤ B ∧ B < 2 ^ 127) :
    -2 ^ 254 ≤ A * B ∧ A * B ≤ 2 ^ 254 := by
  have abs := Int.natAbs_mul A B
  have := Nat.mul_le_mul (show A.natAbs ≤ 2 ^ 127 by omega) (show B.natAbs ≤ 2 ^ 127 by omega)
  rw [← abs, ← Nat.pow_add] at this
  omega

/-- A word is the quotient of a product by a nonzero word exactly when the
product did not wrap, as `mul_divides` has it. -/
theorem divides_word {X Y : U256} (nz : X ≠ 0) (least : ¬(X.toInt < 0 ∧ Y.toInt = -2 ^ 255)) :
    Y = Ir.Op2.eval .sdiv (X * Y) X ↔
      (X.toInt * Y.toInt).bmod (2 ^ 256) = X.toInt * Y.toInt := by
  show Y = (if X = 0 then 0 else (X * Y).sdiv X) ↔ _
  rw [ite_eq_right nz, ← BitVec.toInt_inj, BitVec.toInt_sdiv, BitVec.toInt_mul, eq_comm]
  exact mul_divides (toInt_word_bounds X) (toInt_word_bounds Y)
    (fun h => nz ((word_eq_zero X).2 h)) least

theorem eval_set {n : Nat} {e : Ir.Expr} (h : Reads n e) (c : Ir.Context) (ρ : Ir.Vars)
    (W : U256) : e.eval c (ρ.set n W) = e.eval c ρ :=
  h.eval c fun u hu => by simp only [Ir.Vars.set, Nat.ne_of_lt hu, ite_false]

/-- One checked step: bind a fresh variable to `e` and panic where `bad` of
it is not zero. -/
theorem checked_step {use : Ir.Expr → LowerM Ir.Code} {g g' : Lowering} {code : Ir.Code}
    {e : Ir.Expr} {bad : Ir.Expr → Ir.Expr} {p : Nat}
    (built : (do
        let v ← freshVar
        let k ← use (.var v)
        pure (Ir.Code.let_ v e (.branch (bad (.var v)) (.panic p) k)) : LowerM Ir.Code).run g =
      .ok (code, g'))
    (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine) :
    ((bad (.var g.nextVar)).eval c (s.vars.set g.nextVar (e.eval c s.vars)) = 0 →
      Continues use (fun r => [r]) g g' code c s m (· = [e.eval c s.vars])) ∧
    ((bad (.var g.nextVar)).eval c (s.vars.set g.nextVar (e.eval c s.vars)) ≠ 0 →
      code.run c s m = .reverted (Ir.panicData p)) := by
  obtain ⟨v, g₁, hv, hk⟩ := Wide.bind_ok built
  obtain ⟨rfl, rfl⟩ := Wide.freshVar_ok hv
  obtain ⟨k, g₂, hk, hc⟩ := Wide.bind_ok hk
  obtain ⟨rfl, rfl⟩ := Wide.pure_ok hc
  constructor
  · intro ok
    refine Continues.bound (continues_congr ?_ (Continues.here hk ?_ ?_))
    · exact (run_check c _ m _ p k).trans (ite_eq_left ok)
    · intro e' he'
      rw [List.mem_singleton] at he'
      subst he'
      exact Reads.var (Nat.lt_succ_self _)
    · simp only [List.map_cons, List.map_nil, Ir.Expr.eval, Ir.Vars.set, ite_true]
  · intro bad'
    exact (run_check c _ m _ p k).trans (ite_eq_right bad')

/-- The code of a checked operation lands as `Integer.exact` of an integer
`i`, when its test `bad` is zero exactly where the type holds `i` and the
word result has the integer `i` there. -/
theorem checked_lands {n : Fin 257} {op : Ir.Op2}
    {bad : Ir.Expr → Ir.Expr → Ir.Expr → Ir.Expr} {B : U256 → U256 → U256 → U256}
    (evalBad : ∀ c ρ r a b, (bad r a b).eval c ρ = B (r.eval c ρ) (a.eval c ρ) (b.eval c ρ))
    {xe ye : Ir.Expr} {use : Ir.Expr → LowerM Ir.Code} {g g' : Lowering} {code : Ir.Code}
    (built : (named xe fun x => named ye fun y => do
        let v ← freshVar
        let k ← use (.var v)
        pure (Ir.Code.let_ v (.bin op x y) (.branch (bad (.var v) x y) (.panic 0x11) k))).run g =
      .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) {X Y : U256} (hX : xe.eval c s.vars = X) (hY : ye.eval c s.vars = Y)
    {i : Int} (test : B (op.eval X Y) X Y = 0 ↔ (Integer.int n).holds i = true)
    (exact : (Integer.int n).holds i = true → (op.eval X Y).toInt = i) :
    Lands use (fun r => [r]) g g' code c s m ((Integer.int n).exact i) := by
  have first := Wide.named_continues built rx c s m
  -- The step after both operands are named, run where they have values `X` and `Y`.
  have step : ∀ a b g₃ k g₄ ρ, Reads g₃.nextVar a → Reads g₃.nextVar b → a.eval c ρ = X →
      b.eval c ρ = Y →
      (do
        let v ← freshVar
        let k ← use (.var v)
        pure (Ir.Code.let_ v (.bin op a b) (.branch (bad (.var v) a b) (.panic 0x11) k)) :
        LowerM Ir.Code).run g₃ = .ok (k, g₄) →
      ((Integer.int n).holds i = true →
        Continues use (fun r => [r]) g₃ g₄ k c { s with vars := ρ } m (· = [op.eval X Y])) ∧
      (¬(Integer.int n).holds i = true →
        k.run c { s with vars := ρ } m = .reverted (Ir.panicData 0x11)) := by
    intro a b g₃ k g₄ ρ ra rb ha hb hk
    have both := checked_step (bad := fun r => bad r a b) hk c { s with vars := ρ } m
    have value : (Ir.Expr.bin op a b).eval c ρ = op.eval X Y := by
      show op.eval (a.eval c ρ) (b.eval c ρ) = _
      rw [ha, hb]
    have tested : (bad (.var g₃.nextVar) a b).eval c
        (ρ.set g₃.nextVar ((Ir.Expr.bin op a b).eval c ρ)) = B (op.eval X Y) X Y := by
      rw [evalBad, eval_set ra, eval_set rb, ha, hb, value]
      simp only [Ir.Expr.eval, Ir.Vars.set, ite_true]
    refine ⟨fun holds => ?_, fun holds => both.2 ?_⟩
    · refine (both.1 ?_).weaken fun ws h => ?_
      · show (bad (.var g₃.nextVar) a b).eval c
          (ρ.set g₃.nextVar ((Ir.Expr.bin op a b).eval c ρ)) = 0
        rw [tested]
        exact test.2 holds
      · rw [h]
        show [(Ir.Expr.bin op a b).eval c ρ] = _
        rw [value]
    · show ¬(bad (.var g₃.nextVar) a b).eval c
          (ρ.set g₃.nextVar ((Ir.Expr.bin op a b).eval c ρ)) = 0
      rw [tested]
      exact fun h => holds (test.1 h)
  unfold Integer.exact
  split
  · next holds =>
    refine Lands.of_ok rfl ((Continues.chain (Q := (· = [op.eval X Y])) first ?_).weaken
      fun ws h => ?_)
    · intro a g₁ k g₂ ρ grows hk _ ra agree ha
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
      have second := Wide.named_continues hk (ry.mono grows.1) c { s with vars := ρ } m
      refine Continues.chain second ?_
      intro b g₃ k₂ g₄ ρ' grows' hk₂ _ rb agree' hb
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb
      have hb' : b.eval c ρ' = Y := hb.trans ((ry.eval c agree).trans hY)
      have ha' : a.eval c ρ' = X := ((ra a (.head _)).eval c agree').trans (ha.trans hX)
      exact (step a b g₃ k₂ g₄ ρ' ((ra a (.head _)).mono grows'.1) (rb b (.head _)) ha' hb'
        hk₂).1 holds
    · rw [h]
      show [op.eval X Y] = [(BitVec.ofInt n.val i).signExtend 256]
      rw [← word_of_toInt (exact holds) holds]
  · next holds =>
    refine lands_panic (continues_panics first ?_)
    intro a g₁ k g₂ ρ grows hk ra agree ha
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
    have second := Wide.named_continues hk (ry.mono grows.1) c { s with vars := ρ } m
    refine continues_panics second ?_
    intro b g₃ k₂ g₄ ρ' grows' hk₂ rb agree' hb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb
    have hb' : b.eval c ρ' = Y := hb.trans ((ry.eval c agree).trans hY)
    have ha' : a.eval c ρ' = X := ((ra a (.head _)).eval c agree').trans (ha.trans hX)
    exact (step a b g₃ k₂ g₄ ρ' ((ra a (.head _)).mono grows'.1) (rb b (.head _)) ha' hb'
      hk₂).2 holds

end Omegyu.Compile.Signed
