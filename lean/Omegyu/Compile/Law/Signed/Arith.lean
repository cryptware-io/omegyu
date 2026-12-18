import Omegyu.Compile.Law.Signed.Checked

/-!
# Checked sums, differences and products

Each lands as its meaning, `Integer.exact` of the exact integer.  Below 256
bits a sum or difference, and a product below 129 bits, is exact in the
word, so `ranged` checks it.  At 256 bits a sum or difference wraps exactly
when its comparison with the first operand disagrees with the sign of the
second; a product above 128 bits wraps exactly when its quotient by `x` is
not `y` (`mul_divides`), and below 256 bits it must still be in range.
-/

namespace Omegyu.Compile.Signed

open Wide (Reads Continues Lands Grows)

section

variable {n : Fin 257} (x y : (Ty.int n).denote) {xe ye : Ir.Expr}
  {use : Ir.Expr → LowerM Ir.Code} {g g' : Lowering} {code : Ir.Code}

/-- The integer of a word sum of signed values of at most 255 bits is their
sum. -/
private theorem sum_small (hn : n.val < 256) :
    (x.signExtend 256 + y.signExtend 256).toInt = x.toInt + y.toInt := by
  have bx := toInt_bounds x (k := 254) (by omega)
  have bY := toInt_bounds y (k := 254) (by omega)
  rw [BitVec.toInt_add, toInt_extend x (width n), toInt_extend y (width n)]
  exact bmod_word (by omega) (by omega)

private theorem difference_small (hn : n.val < 256) :
    (x.signExtend 256 - y.signExtend 256).toInt = x.toInt - y.toInt := by
  have bx := toInt_bounds x (k := 254) (by omega)
  have bY := toInt_bounds y (k := 254) (by omega)
  rw [BitVec.toInt_sub, toInt_extend x (width n), toInt_extend y (width n)]
  exact bmod_word (by omega) (by omega)

/-- A checked sum below 256 bits. -/
theorem add_lands (hn : n.val < 256)
    (built : (binOp (SignedOp.add (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.add.eval x y) := by
  simp only [binOp, hn, ite_true] at built
  have lands := ranged_lands hn built (Reads.bin.2 ⟨rx, ry⟩) c s m
  rwa [show (Ir.Expr.bin .add xe ye).eval c s.vars = _ + _ from rfl, word_of_encode hx,
    word_of_encode hy, sum_small x y hn] at lands

/-- A checked difference below 256 bits. -/
theorem sub_lands (hn : n.val < 256)
    (built : (binOp (SignedOp.sub (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.sub.eval x y) := by
  simp only [binOp, hn, ite_true] at built
  have lands := ranged_lands hn built (Reads.bin.2 ⟨rx, ry⟩) c s m
  rwa [show (Ir.Expr.bin .sub xe ye).eval c s.vars = _ - _ from rfl, word_of_encode hx,
    word_of_encode hy, difference_small x y hn] at lands

/-- A checked product of at most 128 bits. -/
theorem mul_lands (hn : n.val ≤ 128)
    (built : (binOp (SignedOp.mul (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.mul.eval x y) := by
  simp only [binOp, hn, ite_true] at built
  have lands := ranged_lands (by omega) built (Reads.bin.2 ⟨rx, ry⟩) c s m
  have product : (x.signExtend 256 * y.signExtend 256).toInt = x.toInt * y.toInt := by
    have bx := toInt_bounds x (k := 127) (by omega)
    have bY := toInt_bounds y (k := 127) (by omega)
    have bxy := mul_half bx bY
    rw [BitVec.toInt_mul, toInt_extend x (width n), toInt_extend y (width n)]
    exact bmod_word (by omega) (by omega)
  rwa [show (Ir.Expr.bin .mul xe ye).eval c s.vars = _ * _ from rfl, word_of_encode hx,
    word_of_encode hy, product] at lands

/-- A checked sum at 256 bits: it wrapped exactly when it is below `x` and
`y` is not negative, or not below `x` and `y` is. -/
theorem add_word_lands (hn : ¬n.val < 256)
    (built : (binOp (SignedOp.add (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.add.eval x y) := by
  simp only [binOp, hn, ite_false] at built
  have full : n.val = 256 := by omega
  have ax := toInt_extend x (width n)
  have ay := toInt_extend y (width n)
  have bx := toInt_bounds x (k := 255) (width n)
  have bY := toInt_bounds y (k := 255) (width n)
  show Lands _ _ _ _ _ _ _ _ ((Integer.int n).exact (x.toInt + y.toInt))
  refine checked_lands (n := n) (op := .add)
    (bad := fun r a b => .bin .xor (.bin .slt r a) (.bin .slt b (lit 0)))
    (B := fun R A B => Ir.Op2.eval .xor (Ir.Op2.eval .slt R A) (Ir.Op2.eval .slt B 0))
    (fun _ _ _ _ _ => rfl) ?_ rx ry c s m (word_of_encode hx) (word_of_encode hy) ?_ ?_
  · with_reducible exact built
  · show Ir.ofBool ((x.signExtend 256 + y.signExtend 256).slt (x.signExtend 256)) ^^^
      Ir.ofBool ((y.signExtend 256).slt 0) = 0 ↔ _
    rw [ofBool_xor_eq_zero, slt_toInt, slt_toInt, BitVec.toInt_add, ax, ay, zero_toInt,
      holds_word full, decide_eq_decide]
    obtain ⟨lo, hi, k, hk⟩ := bmod_word_spec (x.toInt + y.toInt)
    generalize (x.toInt + y.toInt).bmod (2 ^ 256) = R at *
    omega
  · intro holds
    rw [holds_word full] at holds
    show (x.signExtend 256 + y.signExtend 256).toInt = _
    rw [BitVec.toInt_add, ax, ay]
    exact bmod_word holds.1 holds.2

/-- A checked difference at 256 bits: it wrapped exactly when it is below
`x` and `y` is not positive, or not below `x` and `y` is. -/
theorem sub_word_lands (hn : ¬n.val < 256)
    (built : (binOp (SignedOp.sub (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.sub.eval x y) := by
  simp only [binOp, hn, ite_false] at built
  have full : n.val = 256 := by omega
  have ax := toInt_extend x (width n)
  have ay := toInt_extend y (width n)
  have bx := toInt_bounds x (k := 255) (width n)
  have bY := toInt_bounds y (k := 255) (width n)
  show Lands _ _ _ _ _ _ _ _ ((Integer.int n).exact (x.toInt - y.toInt))
  refine checked_lands (n := n) (op := .sub)
    (bad := fun r a b => .bin .xor (.bin .slt r a) (.bin .sgt b (lit 0)))
    (B := fun R A B => Ir.Op2.eval .xor (Ir.Op2.eval .slt R A) (Ir.Op2.eval .sgt B 0))
    (fun _ _ _ _ _ => rfl) built rx ry c s m (word_of_encode hx) (word_of_encode hy) ?_ ?_
  · show Ir.ofBool ((x.signExtend 256 - y.signExtend 256).slt (x.signExtend 256)) ^^^
      Ir.ofBool ((0 : U256).slt (y.signExtend 256)) = 0 ↔ _
    rw [ofBool_xor_eq_zero, slt_toInt, slt_toInt, BitVec.toInt_sub, ax, ay, zero_toInt,
      holds_word full, decide_eq_decide]
    obtain ⟨lo, hi, k, hk⟩ := bmod_word_spec (x.toInt - y.toInt)
    generalize (x.toInt - y.toInt).bmod (2 ^ 256) = R at *
    omega
  · intro holds
    rw [holds_word full] at holds
    show (x.signExtend 256 - y.signExtend 256).toInt = _
    rw [BitVec.toInt_sub, ax, ay]
    exact bmod_word holds.1 holds.2

/-- Solidity's test that a nonzero `X` divides the wrapped product back to
`Y`, as one proposition. -/
private theorem divides_eq_zero (X Y : U256) :
    Ir.Op1.eval .iszero (Ir.Op2.eval .or (Ir.Op1.eval .iszero X)
        (Ir.Op2.eval .eq Y (Ir.Op2.eval .sdiv (X * Y) X))) = 0 ↔
      (X = 0 ∨ Y = Ir.Op2.eval .sdiv (X * Y) X) := by
  show Ir.ofBool ((Ir.ofBool (X == 0) ||| Ir.ofBool (Y == Ir.Op2.eval .sdiv (X * Y) X)) == 0) = 0
    ↔ _
  rw [Wide.ofBool_eq_zero, beq_eq_false_iff_ne, ne_eq, Wide.or_eq_zero, Wide.ofBool_eq_zero,
    Wide.ofBool_eq_zero, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
  constructor
  · intro h
    by_cases zero : X = 0
    · exact .inl zero
    · exact .inr (Classical.byContradiction fun ne => h ⟨zero, ne⟩)
  · rintro (h | h) ⟨a, b⟩
    · exact a h
    · exact b h

/-- The test of a product above 128 and below 256 bits is zero exactly when
the type holds the exact product. -/
private theorem mul_mid_test {N : Nat} (hn : N < 256) (X Y : U256)
    (bY : -2 ^ 254 ≤ Y.toInt ∧ Y.toInt < 2 ^ 254) :
    Ir.Op2.eval .or (Ir.Op1.eval .iszero (Ir.Op2.eval .or (Ir.Op1.eval .iszero X)
        (Ir.Op2.eval .eq Y (Ir.Op2.eval .sdiv (X * Y) X))))
      ((X * Y) ^^^ ((X * Y).setWidth N).signExtend 256) = 0 ↔
      (Integer.int ⟨N, by omega⟩).holds (X.toInt * Y.toInt) = true := by
  show _ ||| _ = 0 ↔ _
  rw [Wide.or_eq_zero, divides_eq_zero, outside_word hn, BitVec.toInt_mul]
  by_cases zero : X = 0
  · rw [(word_eq_zero X).1 zero, Int.zero_mul, bmod_word (i := 0) (by omega) (by omega)]
    exact ⟨fun h => h.2, fun h => ⟨.inl zero, h⟩⟩
  · have least : ¬(X.toInt < 0 ∧ Y.toInt = -2 ^ 255) := by omega
    have holds255 : ∀ i, (Integer.int ⟨N, by omega⟩).holds i = true →
        -2 ^ 255 ≤ i ∧ i < 2 ^ 255 := fun i h =>
      (holds_word (n := ⟨256, by decide⟩) rfl i).1 (holds_mono (show N ≤ 256 by omega) h)
    rw [or_iff_right zero, divides_word zero least]
    constructor
    · rintro ⟨same, holds⟩
      rwa [same] at holds
    · intro holds
      have same := bmod_word (holds255 _ holds).1 (holds255 _ holds).2
      exact ⟨same, by rwa [same]⟩

/-- The test of a product at 256 bits is zero exactly when the exact product
is in the range of a word. -/
private theorem mul_word_test (X Y : U256) :
    Ir.Op2.eval .or (Ir.Op2.eval .and (Ir.Op2.eval .slt X 0)
        (Ir.Op2.eval .eq Y (BitVec.ofInt 256 (-2 ^ (256 - 1))))) (Ir.Op1.eval .iszero
        (Ir.Op2.eval .or (Ir.Op1.eval .iszero X) (Ir.Op2.eval .eq Y (Ir.Op2.eval .sdiv (X * Y) X))))
      = 0 ↔ -2 ^ 255 ≤ X.toInt * Y.toInt ∧ X.toInt * Y.toInt < 2 ^ 255 := by
  have hL : (BitVec.ofInt 256 (-2 ^ (256 - 1))).toInt = -2 ^ 255 :=
    least_word (n := 256) (by decide) (by decide)
  have eqL : Y = BitVec.ofInt 256 (-2 ^ (256 - 1)) ↔ Y.toInt = -2 ^ 255 := by
    rw [← BitVec.toInt_inj, hL]
  have bx := toInt_word_bounds X
  have bY := toInt_word_bounds Y
  show Ir.ofBool _ &&& Ir.ofBool _ ||| _ = 0 ↔ _
  rw [Wide.or_eq_zero, divides_eq_zero, ofBool_and_eq_zero, slt_toInt, decide_eq_true_eq,
    beq_iff_eq, zero_toInt, eqL]
  by_cases zero : X = 0
  · rw [(word_eq_zero X).1 zero, Int.zero_mul]
    exact ⟨fun _ => by omega, fun _ => ⟨by omega, .inl zero⟩⟩
  · by_cases least : X.toInt < 0 ∧ Y.toInt = -2 ^ 255
    · have neg := least.1
      rw [least.2]
      exact ⟨fun h => (h.1 ⟨neg, rfl⟩).elim, fun h => by omega⟩
    · rw [or_iff_right zero, divides_word zero least]
      obtain ⟨lo, hi, k, hk⟩ := bmod_word_spec (X.toInt * Y.toInt)
      constructor
      · rintro ⟨_, same⟩
        omega
      · intro holds
        exact ⟨least, bmod_word holds.1 holds.2⟩

/-- A checked product above 128 and below 256 bits. -/
theorem mul_mid_lands (big : ¬n.val ≤ 128) (hn : n.val < 256)
    (built : (binOp (SignedOp.mul (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.mul.eval x y) := by
  simp only [binOp, big, hn, ite_true, ite_false] at built
  have ax := toInt_extend x (width n)
  have ay := toInt_extend y (width n)
  have bx := toInt_bounds x (k := 255) (width n)
  have bY := toInt_bounds y (k := 254) (by omega)
  show Lands _ _ _ _ _ _ _ _ ((Integer.int n).exact (x.toInt * y.toInt))
  refine checked_lands (n := n) (op := .mul)
    (bad := fun r a b => .bin .or (.un .iszero (.bin .or (.un .iszero a)
      (.bin .eq b (.bin .sdiv r a)))) (outside n.val r))
    (B := fun R A B => Ir.Op2.eval .or (Ir.Op1.eval .iszero (Ir.Op2.eval .or
      (Ir.Op1.eval .iszero A) (Ir.Op2.eval .eq B (Ir.Op2.eval .sdiv R A))))
      (R ^^^ (R.setWidth n.val).signExtend 256))
    (fun c ρ r a b => by
      show Ir.Op2.eval .or _ ((outside n.val r).eval c ρ) = _
      rw [outside_value]
      rfl)
    built rx ry c s m (word_of_encode hx) (word_of_encode hy) ?_ ?_
  · have test := mul_mid_test hn (x.signExtend 256) (y.signExtend 256) (by rw [ay]; exact bY)
    rw [ax, ay] at test
    exact test
  · intro holds
    have holds' := (holds_word (n := ⟨256, by decide⟩) rfl _).1 (holds_mono (width n) holds)
    show (x.signExtend 256 * y.signExtend 256).toInt = _
    rw [BitVec.toInt_mul, ax, ay]
    exact bmod_word holds'.1 holds'.2

/-- A checked product at 256 bits: it wrapped exactly when `sdiv` does not
give `y` back, or when `x` is negative and `y` the least word. -/
theorem mul_word_lands (hn : ¬n.val < 256)
    (built : (binOp (SignedOp.mul (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.mul.eval x y) := by
  have full : n.val = 256 := by omega
  simp only [binOp, show ¬n.val ≤ 128 by omega, hn, ite_false] at built
  have ax := toInt_extend x (width n)
  have ay := toInt_extend y (width n)
  have bx := toInt_bounds x (k := 255) (width n)
  have bY := toInt_bounds y (k := 255) (width n)
  have hL : (BitVec.ofInt 256 (-2 ^ (256 - 1))).toInt = -2 ^ 255 :=
    least_word (n := 256) (by decide) (by decide)
  show Lands _ _ _ _ _ _ _ _ ((Integer.int n).exact (x.toInt * y.toInt))
  refine checked_lands (n := n) (op := .mul)
    (bad := fun r a b => .bin .or (.bin .and (.bin .slt a (lit 0)) (.bin .eq b (least 256)))
      (.un .iszero (.bin .or (.un .iszero a) (.bin .eq b (.bin .sdiv r a)))))
    (B := fun R A B => Ir.Op2.eval .or (Ir.Op2.eval .and (Ir.Op2.eval .slt A 0)
      (Ir.Op2.eval .eq B (BitVec.ofInt 256 (-2 ^ (256 - 1))))) (Ir.Op1.eval .iszero
      (Ir.Op2.eval .or (Ir.Op1.eval .iszero A) (Ir.Op2.eval .eq B (Ir.Op2.eval .sdiv R A)))))
    (fun _ _ _ _ _ => rfl) built rx ry c s m (word_of_encode hx) (word_of_encode hy) ?_ ?_
  · have test := mul_word_test (x.signExtend 256) (y.signExtend 256)
    rw [ax, ay, ← holds_word full] at test
    exact test
  · intro holds
    rw [holds_word full] at holds
    show (x.signExtend 256 * y.signExtend 256).toInt = _
    rw [BitVec.toInt_mul, ax, ay]
    exact bmod_word holds.1 holds.2

end

end Omegyu.Compile.Signed
