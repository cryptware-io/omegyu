import Omegyu.Compile.Law.Signed.Checked

/-!
# Checked quotients and remainders

Both name the divisor and panic with `0x12` where it is zero
(`divisor_lands`).  A quotient rounded toward zero is at most its dividend
apart from zero, so below 256 bits it is exact in the word and `ranged`
checks it; at 256 bits only the least word divided by -1 leaves the range
(`div_holds`).  A remainder is always in range.
-/

namespace Omegyu.Compile.Signed

open Wide (Reads Continues Lands Grows)

section

variable {n : Fin 257} (x y : (Ty.int n).denote) {xe ye : Ir.Expr}
  {use : Ir.Expr → LowerM Ir.Code} {g g' : Lowering} {code : Ir.Code}

/-- Code that names the divisor and runs `inner` on it where it is not zero
panics with `0x12` where it is, and otherwise lands as `inner` does. -/
theorem divisor_lands {inner : Ir.Expr → LowerM Ir.Code} {r : Except Failure (Ty.int n).denote}
    (built : (named ye fun y => do
        let q ← inner y
        pure (Ir.Code.branch y q (.panic 0x12))).run g = .ok (code, g'))
    (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)
    (hy : ye.eval c s.vars = y.signExtend 256)
    (next : y ≠ 0 → ∀ b g₁ q g₂ ρ, Grows g g₁ → (inner b).run g₁ = .ok (q, g₂) →
      Reads g₁.nextVar b → (∀ v, v < g.nextVar → ρ v = s.vars v) →
      b.eval c ρ = y.signExtend 256 → Lands use (fun r => [r]) g₁ g₂ q c { s with vars := ρ } m r) :
    Lands use (fun r => [r]) g g' code c s m (if y = 0 then throw (.panic 0x12) else r) := by
  refine Continues.lands (Wide.named_continues built ry c s m) ?_
  intro b g₁ k g₂ ρ grows hk _ rb agree hb
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb
  obtain ⟨q, g₃, hq, hk⟩ := Wide.bind_ok hk
  obtain ⟨rfl, rfl⟩ := Wide.pure_ok hk
  have hb' : b.eval c ρ = y.signExtend 256 := hb.trans hy
  by_cases zero : y = 0
  · rw [ite_eq_left zero]
    refine lands_panic ((Wide.run_branch b q _ c _ m).trans ?_)
    rw [ite_eq_right fun h => h (hb'.trans ((extend_eq_zero y (width n)).2 zero))]
    rfl
  · rw [ite_eq_right zero]
    refine lands_congr ((Wide.run_branch b q _ c _ m).trans (ite_eq_left ?_))
      (next zero b g₁ q g₂ ρ grows hq (rb b (.head _)) agree hb')
    show b.eval c ρ ≠ 0
    rw [hb', ne_eq, extend_eq_zero y (width n)]
    exact zero

/-- The word quotient of nonzero words. -/
private theorem sdiv_toInt (X Y : U256) (nz : Y ≠ 0) :
    (Ir.Op2.eval .sdiv X Y).toInt = (X.toInt.tdiv Y.toInt).bmod (2 ^ 256) := by
  show (if Y = 0 then 0 else X.sdiv Y).toInt = _
  rw [ite_eq_right nz, BitVec.toInt_sdiv]

/-- A checked quotient below 256 bits. -/
theorem div_lands (hn : n.val < 256)
    (built : (binOp (SignedOp.div (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.div.eval x y) := by
  simp only [binOp, hn, ite_true] at built
  show Lands _ _ _ _ _ _ _ _
    (if y = 0 then throw (.panic 0x12) else (Integer.int n).exact (x.toInt.tdiv y.toInt))
  refine divisor_lands y built ry c s m (word_of_encode hy) ?_
  intro zero b g₁ q g₂ ρ grows hq rb agree hb
  have lands := ranged_lands hn hq (Reads.bin.2 ⟨rx.mono grows.1, rb⟩) c { s with vars := ρ } m
  have bx := toInt_bounds x (k := 254) (by omega)
  have nz : y.signExtend 256 ≠ 0 := fun h => zero ((extend_eq_zero y (width n)).1 h)
  have value : ((Ir.Expr.bin .sdiv xe b).eval c ρ).toInt = x.toInt.tdiv y.toInt := by
    show (Ir.Op2.eval .sdiv (xe.eval c ρ) (b.eval c ρ)).toInt = _
    rw [rx.eval c agree, word_of_encode hx, hb, sdiv_toInt _ _ nz, toInt_extend x (width n),
      toInt_extend y (width n)]
    have := tdiv_bounds (A := x.toInt) (B := y.toInt) (k := 2 ^ 254) ⟨by omega, by omega⟩
    exact bmod_word (by omega) (by omega)
  rwa [value] at lands

/-- A checked quotient at 256 bits: only the least word divided by -1 is
out of range. -/
theorem div_word_lands (hn : ¬n.val < 256)
    (built : (binOp (SignedOp.div (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.div.eval x y) := by
  simp only [binOp, hn, ite_false] at built
  have full : n.val = 256 := by omega
  show Lands _ _ _ _ _ _ _ _
    (if y = 0 then throw (.panic 0x12) else (Integer.int n).exact (x.toInt.tdiv y.toInt))
  refine divisor_lands y built ry c s m (word_of_encode hy) ?_
  intro zero b g₁ q g₂ ρ grows hq rb agree hb
  have nz : y.signExtend 256 ≠ 0 := fun h => zero ((extend_eq_zero y (width n)).1 h)
  have ax := toInt_extend x (width n)
  have ay := toInt_extend y (width n)
  have bx := toInt_bounds x (k := 255) (width n)
  have yz : y.toInt ≠ 0 := fun h => nz ((word_eq_zero _).2 (ay.trans h))
  have hL : ((least 256).eval c ρ).toInt = -2 ^ 255 := least_toInt (by decide) (by decide) c ρ
  -- The quotient is in range exactly when the operands are not the least word and -1.
  have over : ∀ a ρ', a.eval c ρ' = x.signExtend 256 → b.eval c ρ' = y.signExtend 256 →
      ((Ir.Expr.bin .and (.bin .eq a (least 256)) (.bin .eq b ones)).eval c ρ' = 0 ↔
        (Integer.int n).holds (x.toInt.tdiv y.toInt) = true) := by
    intro a ρ' ha hb'
    show Ir.ofBool _ &&& Ir.ofBool _ = 0 ↔ _
    rw [ofBool_and_eq_zero, beq_iff_eq, beq_iff_eq, ha, hb', ← BitVec.toInt_inj,
      ← BitVec.toInt_inj, ax, ay, ones_toInt, holds_word full,
      show (least 256).eval c ρ' = (least 256).eval c ρ from rfl, hL]
    exact (div_holds bx yz).symm
  refine Continues.lands (Wide.named_continues hq (rx.mono grows.1) c { s with vars := ρ } m) ?_
  intro a g₃ k g₄ ρ' grows' hk _ ra agree' ha
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
  obtain ⟨k', g₅, hk', hk⟩ := Wide.bind_ok hk
  obtain ⟨rfl, rfl⟩ := Wide.pure_ok hk
  have ha' : a.eval c ρ' = x.signExtend 256 :=
    ha.trans ((rx.eval c agree).trans (word_of_encode hx))
  have hb' : b.eval c ρ' = y.signExtend 256 := (rb.eval c agree').trans hb
  unfold Integer.exact
  split
  · next holds =>
    refine Lands.of_ok rfl (continues_congr ((run_check c _ m _ _ _).trans
      (ite_eq_left ((over a ρ' ha' hb').2 holds))) (Continues.here hk' ?_ ?_))
    · intro e he
      rw [List.mem_singleton] at he
      subst he
      exact Reads.bin.2 ⟨ra a (.head _), rb.mono grows'.1⟩
    · show [Ir.Op2.eval .sdiv (a.eval c ρ') (b.eval c ρ')] = [_]
      rw [ha', hb']
      congr 1
      refine word_of_toInt ?_ holds
      rw [sdiv_toInt _ _ nz, ax, ay]
      exact bmod_word ((holds_word full _).1 holds).1 ((holds_word full _).1 holds).2
  · next holds =>
    refine lands_panic ((run_check c _ m _ _ _).trans (ite_eq_right ?_))
    exact fun h => holds ((over a ρ' ha' hb').1 h)

/-- A checked remainder, of the dividend's sign. -/
theorem mod_lands
    (built : (binOp (SignedOp.mod (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.mod.eval x y) := by
  simp only [binOp] at built
  show Lands _ _ _ _ _ _ _ _
    (if y = 0 then throw (.panic 0x12) else (pure (x.srem y) : Except Failure (Ty.int n).denote))
  refine divisor_lands y built ry c s m (word_of_encode hy) ?_
  intro zero b g₁ q g₂ ρ grows hq rb agree hb
  have nz : y.signExtend 256 ≠ 0 := fun h => zero ((extend_eq_zero y (width n)).1 h)
  refine Lands.of_ok rfl (Continues.here hq ?_ ?_)
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    exact Reads.bin.2 ⟨rx.mono grows.1, rb⟩
  · show [Ir.Op2.eval .smod (xe.eval c ρ) (b.eval c ρ)] = [_]
    rw [rx.eval c agree, word_of_encode hx, hb]
    show [if y.signExtend 256 = 0 then 0 else _] = _
    rw [ite_eq_right nz]
    congr 1
    apply BitVec.toInt_inj.1
    rw [BitVec.toInt_srem, toInt_extend _ (width n), toInt_extend _ (width n),
      toInt_extend _ (width n), BitVec.toInt_srem]

end

end Omegyu.Compile.Signed
