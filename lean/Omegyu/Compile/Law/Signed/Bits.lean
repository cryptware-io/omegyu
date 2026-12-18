import Omegyu.Compile.Law.Signed.Word

/-!
# Wrapping arithmetic, bits, shifts and comparisons

None of these fail.  A wrapping sum, difference or product computes in the
word and sign-extends its low `n` bits, whose integer is the exact one
reduced into the range of `n` bits, as the meaning's (`wrap_word`).  Bits of
sign-extended words are the sign-extended bits.  A shift to the left keeps
the low `n` bits; one to the right copies the sign, which from `n` bits on
gives the same 0 or -1 as a shift by `n` (`shift_saturates`).
-/

namespace Omegyu.Compile.Signed

open Wide (Reads Continues Lands Grows)

section

variable {n : Fin 257} (x : (Ty.int n).denote) {xe ye : Ir.Expr}
  {use : Ir.Expr → LowerM Ir.Code} {g g' : Lowering} {code : Ir.Code}

/-- A word sign-extended from its low `n` bits is the word of a value whose
integer is the word's reduced into the range of `n` bits. -/
private theorem wrap_word {n : Fin 257} (r : BitVec n.val) (W : U256)
    (h : W.toInt.bmod (2 ^ n.val) = r.toInt) :
    (W.setWidth n.val).signExtend 256 = r.signExtend 256 := by
  apply BitVec.toInt_inj.1
  rw [toInt_extended _ (width n), toInt_extend _ (width n)]
  exact h

private theorem bmod_word_bmod (i : Int) :
    (i.bmod (2 ^ 256)).bmod (2 ^ n.val) = i.bmod (2 ^ n.val) :=
  Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 (width n))

variable (y : (Ty.int n).denote)

/-- A wrapping sum. -/
theorem wrapAdd_lands
    (built : (binOp (SignedOp.wrapAdd (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.wrapAdd.eval x y) := by
  simp only [binOp] at built
  refine use_lands built (signExtended_reads (Reads.bin.2 ⟨rx, ry⟩)) c s m ?_
  show [(signExtended n.val (.bin .add xe ye)).eval c s.vars] = [(x + y).signExtend 256]
  rw [signExtended_eval, show (Ir.Expr.bin .add xe ye).eval c s.vars = _ + _ from rfl,
    word_of_encode hx, word_of_encode hy, wrap_word]
  rw [BitVec.toInt_add, BitVec.toInt_add, toInt_extend x (width n), toInt_extend y (width n),
    bmod_word_bmod]

/-- A wrapping difference. -/
theorem wrapSub_lands
    (built : (binOp (SignedOp.wrapSub (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.wrapSub.eval x y) := by
  simp only [binOp] at built
  refine use_lands built (signExtended_reads (Reads.bin.2 ⟨rx, ry⟩)) c s m ?_
  show [(signExtended n.val (.bin .sub xe ye)).eval c s.vars] = [(x - y).signExtend 256]
  rw [signExtended_eval, show (Ir.Expr.bin .sub xe ye).eval c s.vars = _ - _ from rfl,
    word_of_encode hx, word_of_encode hy, wrap_word]
  rw [BitVec.toInt_sub, BitVec.toInt_sub, toInt_extend x (width n), toInt_extend y (width n),
    bmod_word_bmod]

/-- A wrapping product. -/
theorem wrapMul_lands
    (built : (binOp (SignedOp.wrapMul (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.wrapMul.eval x y) := by
  simp only [binOp] at built
  refine use_lands built (signExtended_reads (Reads.bin.2 ⟨rx, ry⟩)) c s m ?_
  show [(signExtended n.val (.bin .mul xe ye)).eval c s.vars] = [(x * y).signExtend 256]
  rw [signExtended_eval, show (Ir.Expr.bin .mul xe ye).eval c s.vars = _ * _ from rfl,
    word_of_encode hx, word_of_encode hy, wrap_word]
  rw [BitVec.toInt_mul, BitVec.toInt_mul, toInt_extend x (width n), toInt_extend y (width n),
    bmod_word_bmod]

/-- Sign extension commutes with a bitwise operation `op` whose sign bit is
`f` of the operands'. -/
private theorem extend_bitwise {op : BitVec n.val → BitVec n.val → BitVec n.val}
    {op' : U256 → U256 → U256} {f : Bool → Bool → Bool}
    (h : ∀ i, (op' (x.signExtend 256) (y.signExtend 256)).getLsbD i =
      f ((x.signExtend 256).getLsbD i) ((y.signExtend 256).getLsbD i))
    (h' : ∀ i, (op x y).getLsbD i = f (x.getLsbD i) (y.getLsbD i))
    (msb : (op x y).msb = f x.msb y.msb) :
    op' (x.signExtend 256) (y.signExtend 256) = (op x y).signExtend 256 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [h, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
  simp only [hi, decide_true, Bool.true_and]
  split
  · rw [h']
  · rw [msb]

/-- Bitwise and. -/
theorem bitAnd_lands
    (built : (binOp (SignedOp.bitAnd (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.bitAnd.eval x y) := by
  simp only [binOp] at built
  refine use_lands built (Reads.bin.2 ⟨rx, ry⟩) c s m ?_
  show [xe.eval c s.vars &&& ye.eval c s.vars] = [(x &&& y).signExtend 256]
  rw [word_of_encode hx, word_of_encode hy]
  congr 1
  exact extend_bitwise x y (op := (· &&& ·)) (f := (· && ·)) (fun _ => BitVec.getLsbD_and)
    (fun _ => BitVec.getLsbD_and) BitVec.msb_and

/-- Bitwise or. -/
theorem bitOr_lands
    (built : (binOp (SignedOp.bitOr (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.bitOr.eval x y) := by
  simp only [binOp] at built
  refine use_lands built (Reads.bin.2 ⟨rx, ry⟩) c s m ?_
  show [xe.eval c s.vars ||| ye.eval c s.vars] = [(x ||| y).signExtend 256]
  rw [word_of_encode hx, word_of_encode hy]
  congr 1
  exact extend_bitwise x y (op := (· ||| ·)) (f := (· || ·)) (fun _ => BitVec.getLsbD_or)
    (fun _ => BitVec.getLsbD_or) BitVec.msb_or

/-- Bitwise exclusive or. -/
theorem bitXor_lands
    (built : (binOp (SignedOp.bitXor (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.bitXor.eval x y) := by
  simp only [binOp] at built
  refine use_lands built (Reads.bin.2 ⟨rx, ry⟩) c s m ?_
  show [xe.eval c s.vars ^^^ ye.eval c s.vars] = [(x ^^^ y).signExtend 256]
  rw [word_of_encode hx, word_of_encode hy]
  congr 1
  exact extend_bitwise x y (op := (· ^^^ ·)) (f := (· ^^ ·)) (fun _ => BitVec.getLsbD_xor)
    (fun _ => BitVec.getLsbD_xor) BitVec.msb_xor

/-- A signed comparison. -/
theorem lt_lands
    (built : (binOp (SignedOp.lt (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.lt.eval x y) := by
  simp only [binOp] at built
  refine use_lands built (Reads.bin.2 ⟨rx, ry⟩) c s m ?_
  show [Ir.ofBool ((xe.eval c s.vars).slt (ye.eval c s.vars))] = [Ir.ofBool (x.slt y)]
  rw [word_of_encode hx, word_of_encode hy, slt_toInt, toInt_extend x (width n),
    toInt_extend y (width n)]
  rfl

/-- A signed comparison, at most. -/
theorem le_lands
    (built : (binOp (SignedOp.le (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode (.int n) y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.le.eval x y) := by
  simp only [binOp] at built
  refine use_lands built (Reads.un.2 (Reads.bin.2 ⟨rx, ry⟩)) c s m ?_
  show [Ir.ofBool (Ir.ofBool ((ye.eval c s.vars).slt (xe.eval c s.vars)) == 0)] =
    [Ir.ofBool (decide (x.toInt ≤ y.toInt))]
  rw [word_of_encode hx, word_of_encode hy, slt_toInt, toInt_extend x (width n),
    toInt_extend y (width n)]
  by_cases h : y.toInt < x.toInt
  · rw [decide_eq_true h, decide_eq_false (by omega)]
    rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]
    rfl

end

section

variable {n : Fin 257} (x : (Ty.int n).denote) (y : (Ty.u256).denote) {xe ye : Ir.Expr}
  {use : Ir.Expr → LowerM Ir.Code} {g g' : Lowering} {code : Ir.Code}

/-- The word of an unsigned shift amount is itself. -/
private theorem amount_word {W : U256} (h : [W] = Ty.encode .u256 y) : W = y :=
  (List.cons.inj h).1.trans (BitVec.setWidth_eq y)

/-- The low `n` bits of a word shifted left are its value shifted left. -/
private theorem shl_low (k : Nat) :
    (if k < 256 then x.signExtend 256 <<< k else 0).setWidth n.val =
      if k < n.val then x <<< k else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases small : k < n.val
  · rw [ite_eq_left (by omega : k < 256), ite_eq_left small]
    by_cases ik : i < k
    · simp [ik]
    · simp [BitVec.getElem_signExtend, ik, hi, show i < 256 by omega,
        show i - k < n.val by omega]
  · rw [ite_eq_right small]
    by_cases big : k < 256
    · rw [ite_eq_left big]
      simp [show i < k by omega]
    · rw [ite_eq_right big]
      simp

/-- A shift to the left, losing the bits shifted out of `n` bits. -/
theorem shl_lands
    (built : (binOp (SignedOp.shl (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode .u256 y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.shl.eval x y) := by
  simp only [binOp] at built
  refine use_lands built (signExtended_reads (Reads.bin.2 ⟨ry, rx⟩)) c s m ?_
  show [(signExtended n.val (.bin .shl ye xe)).eval c s.vars] =
    [(if y.toNat < n.val then x <<< y.toNat else 0).signExtend 256]
  rw [signExtended_eval]
  show [((if (ye.eval c s.vars).toNat < 256 then xe.eval c s.vars <<< (ye.eval c s.vars).toNat
    else 0).setWidth n.val).signExtend 256] = _
  rw [amount_word y hy, word_of_encode hx, shl_low]

/-- A shift to the right by `k` from `n` bits on gives the same as one by
`n`. -/
private theorem shift_saturates {w : Nat} (v : BitVec w) (k : Nat) :
    v.toInt >>> k = v.toInt >>> min k w := by
  by_cases h : k ≤ w
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
    have lo := BitVec.le_toInt v
    have hi := BitVec.toInt_lt (x := v)
    have half : (2 : Int) ^ (w - 1) = ((2 ^ (w - 1) : Nat) : Int) := by simp
    have mw : ((2 ^ (w - 1) : Nat) : Int) ≤ ((2 ^ w : Nat) : Int) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
    have mk : ((2 ^ w : Nat) : Int) ≤ ((2 ^ k : Nat) : Int) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
    have pw : (0 : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos w
    by_cases neg : v.toInt < 0
    · rw [((Int.ediv_emod_unique (r := v.toInt + ((2 ^ k : Nat) : Int)) (q := -1)
          (by omega)).2 ⟨by omega, by omega, by omega⟩).1,
        ((Int.ediv_emod_unique (r := v.toInt + ((2 ^ w : Nat) : Int)) (q := -1)
          pw).2 ⟨by omega, by omega, by omega⟩).1]
    · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega),
        Int.ediv_eq_zero_of_lt (by omega) (by omega)]

/-- A shift to the right copying the sign. -/
theorem shr_lands
    (built : (binOp (SignedOp.shr (n := n)) xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) (hx : [xe.eval c s.vars] = Ty.encode (.int n) x)
    (hy : [ye.eval c s.vars] = Ty.encode .u256 y) :
    Lands use (fun r => [r]) g g' code c s m (SignedOp.shr.eval x y) := by
  simp only [binOp] at built
  refine use_lands built (Reads.bin.2 ⟨ry, rx⟩) c s m ?_
  show [(xe.eval c s.vars).sshiftRight (ye.eval c s.vars).toNat] =
    [(x.sshiftRight (min y.toNat n.val)).signExtend 256]
  rw [amount_word y hy, word_of_encode hx]
  congr 1
  apply BitVec.toInt_inj.1
  rw [BitVec.toInt_sshiftRight, toInt_extend _ (width n), toInt_extend _ (width n),
    BitVec.toInt_sshiftRight, shift_saturates]

end

end Omegyu.Compile.Signed
