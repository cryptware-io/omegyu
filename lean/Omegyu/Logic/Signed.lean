import Omegyu.Lang.Expr

/-!
# Integers on `Int`

What an author reasons with about checked arithmetic and conversions: each
succeeds exactly when the exact integer result is in the range of its type,
with a value that is that integer, and otherwise fails with Solidity's
overflow panic.  `Integer.exact` is that shape once; the signed operations,
negation and the checked conversions between integer types (`UnOp.fit`, an
unsigned narrowing among them) are instances of it.  A shift means what it
did before its amount was bounded for computing.

Changes to the definitions that these proofs reject, each made and undone
on 2026-12-12:

| Change | Rejected by |
|---|---|
| `Integer.holds` takes `2 ^ (n - 1)` into the range of `int n` | `holds_int`, `toInt_ofInt` |
| `Integer.toInt` signs `uint n` |`holds_toInt`, `toInt_ofInt`, `narrow_ok`, `narrow_error` |
| `Integer.exact` fails with `Panic(0x12)` | `exact_error` |
| `SignedOp.eval` subtracts for `add` | `add_ok`, `add_error` |
| `SignedOp.eval` rounds a quotient down (`Int.ediv`) | `div_ok`, `div_error` |
| `SignedOp.eval` fails with `Panic(0x11)` for a zero divisor | `div_error` |
| `SignedOp.eval` gives a remainder the divisor's sign (`BitVec.smod`) | `mod_ok` |
| `SignedOp.eval` compares unsigned for `lt` | `lt_eval` |
| `SignedOp.eval` shifts left only below the width less one | `SignedOp.shl_eval` |
| `SignedOp.eval` shifts right with zeros | `shr_eval` |
| `BinOp.eval` shifts a word left only below the width less one | `BinOp.shl_eval` |
| `UnOp.eval` negates with wrapping | `neg_ok`, `neg_error` |
| `UnOp.eval` converts with wrapping for `fit` | `fit_ok`, `fit_error` |
-/

namespace Omegyu

namespace Integer

/-- The range of a signed type of at least one bit, as bounds. -/
theorem holds_int (n : Fin 257) (i : Int) (wide : 0 < n.val) :
    (int n).holds i = true ↔ -2 ^ (n.val - 1) ≤ i ∧ i < 2 ^ (n.val - 1) := by
  have two : (2 : Int) ^ n.val = 2 * 2 ^ (n.val - 1) := by
    rw [← Int.pow_succ', Nat.sub_add_cancel wide]
  simp only [holds, two]
  constructor
  · intro h
    have := of_decide_eq_true h
    omega
  · intro h
    exact decide_eq_true (by omega)

/-- An integer a type holds is read back from the value it is there. -/
theorem toInt_ofInt (t : Integer τ) {i : Int} (h : t.holds i = true) :
    t.toInt (t.ofInt i) = i := by
  cases t with
  | uint n | wide k =>
    simp only [holds] at h
    have h := of_decide_eq_true h
    simp only [toInt, ofInt, BitVec.toNat_ofInt, Int.natCast_pow, Int.cast_ofNat_Int]
    rw [Int.emod_eq_of_lt h.1 h.2, Int.toNat_of_nonneg h.1]
  | int n =>
    simp only [holds] at h
    have h := of_decide_eq_true h
    simp only [toInt, ofInt, BitVec.toInt_ofInt]
    apply Int.bmod_eq_of_le <;> simp only [Int.natCast_pow, Int.cast_ofNat_Int] <;> omega

/-- Every value of a type is an integer the type holds. -/
theorem holds_toInt (t : Integer τ) (x : τ.denote) : t.holds (t.toInt x) = true := by
  cases t with
  | uint n | wide k =>
    have := x.isLt
    simp only [holds, toInt]
    exact decide_eq_true ⟨Int.natCast_nonneg _, by exact_mod_cast this⟩
  | int n =>
    have := x.isLt
    have p : ((2 ^ n.val : Nat) : Int) = 2 ^ n.val := by simp
    simp only [holds, toInt, BitVec.toInt_eq_toNat_cond]
    apply decide_eq_true
    split <;> omega

/-- A value is the value its integer is. -/
theorem ofInt_toInt (t : Integer τ) (x : τ.denote) : t.ofInt (t.toInt x) = x := by
  cases t with
  | uint n | wide k => simp [toInt, ofInt]
  | int n => exact BitVec.ofInt_toInt

/-- A checked result is a value exactly when the value is the integer. -/
theorem exact_ok (t : Integer τ) (i : Int) (v : τ.denote) :
    t.exact i = .ok v ↔ t.toInt v = i := by
  unfold exact
  split
  · next h =>
    constructor
    · intro same
      cases same
      exact toInt_ofInt t h
    · intro read
      rw [← read, ofInt_toInt]
      rfl
  · next h =>
    constructor
    · intro failed
      cases failed
    · intro read
      exact absurd (read ▸ holds_toInt t v) h

/-- A checked result fails exactly when the type does not hold the
integer, with an overflow. -/
theorem exact_error (t : Integer τ) (i : Int) (e : Failure) :
    t.exact i = .error e ↔ t.holds i = false ∧ e = .panic 0x11 := by
  unfold exact
  split
  · next h =>
    simp only [h, Bool.true_eq_false, false_and, iff_false]
    intro failed
    cases failed
  · next h =>
    simp only [Bool.not_eq_true] at h
    simp only [h, true_and]
    constructor
    · intro failed
      cases failed
      rfl
    · intro same
      rw [same]
      rfl

end Integer

namespace SignedOp

variable {n : Fin 257} (x y r : BitVec n.val) (s : U256) (e : Failure)

theorem add_ok : add.eval x y = .ok r ↔ r.toInt = x.toInt + y.toInt :=
  Integer.exact_ok (.int n) _ r

theorem add_error :
    add.eval x y = .error e ↔ (Integer.int n).holds (x.toInt + y.toInt) = false ∧ e = .panic 0x11 :=
  Integer.exact_error (.int n) _ e

theorem sub_ok : sub.eval x y = .ok r ↔ r.toInt = x.toInt - y.toInt :=
  Integer.exact_ok (.int n) _ r

theorem sub_error :
    sub.eval x y = .error e ↔ (Integer.int n).holds (x.toInt - y.toInt) = false ∧ e = .panic 0x11 :=
  Integer.exact_error (.int n) _ e

theorem mul_ok : mul.eval x y = .ok r ↔ r.toInt = x.toInt * y.toInt :=
  Integer.exact_ok (.int n) _ r

theorem mul_error :
    mul.eval x y = .error e ↔ (Integer.int n).holds (x.toInt * y.toInt) = false ∧ e = .panic 0x11 :=
  Integer.exact_error (.int n) _ e

/-- A quotient rounds toward zero. -/
theorem div_ok : div.eval x y = .ok r ↔ y ≠ 0 ∧ r.toInt = x.toInt.tdiv y.toInt := by
  by_cases zero : y = 0
  · simp only [eval, zero, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
    intro failed
    cases failed
  · simp only [eval, zero, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    exact Integer.exact_ok (.int n) _ r

theorem div_error :
    div.eval x y = .error e ↔ (y = 0 ∧ e = .panic 0x12) ∨
      (y ≠ 0 ∧ (Integer.int n).holds (x.toInt.tdiv y.toInt) = false ∧ e = .panic 0x11) := by
  by_cases zero : y = 0
  · simp only [eval, zero, ↓reduceIte, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    constructor
    · intro failed
      cases failed
      rfl
    · intro same
      rw [same]
      rfl
  · simp only [eval, zero, ↓reduceIte, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    exact Integer.exact_error (.int n) _ e

/-- A remainder has the dividend's sign, and never overflows. -/
theorem mod_ok : mod.eval x y = .ok r ↔ y ≠ 0 ∧ r.toInt = x.toInt.tmod y.toInt := by
  by_cases zero : y = 0
  · simp only [eval, zero, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
    intro failed
    cases failed
  · simp only [eval, zero, ↓reduceIte, ne_eq, not_false_eq_true, true_and, ← BitVec.toInt_srem,
      BitVec.toInt_inj]
    constructor
    · intro same
      cases same
      rfl
    · intro same
      rw [same]
      rfl

theorem mod_error : mod.eval x y = .error e ↔ y = 0 ∧ e = .panic 0x12 := by
  by_cases zero : y = 0
  · simp only [eval, zero, ↓reduceIte, true_and]
    constructor
    · intro failed
      cases failed
      rfl
    · intro same
      rw [same]
      rfl
  · simp only [eval, zero, ↓reduceIte, false_and, iff_false]
    intro failed
    cases failed

theorem lt_eval : lt.eval x y = .ok (decide (x.toInt < y.toInt)) := rfl

theorem le_eval : le.eval x y = .ok (decide (x.toInt ≤ y.toInt)) := rfl

/-- A shift to the left by any amount: bounding it changes nothing. -/
theorem shl_eval : shl.eval x s = .ok (x <<< s.toNat) := by
  show Except.ok _ = _
  congr 1
  split
  · rfl
  · next far => exact (BitVec.shiftLeft_eq_zero (by omega)).symm

/-- A signed integer of `w` bits over a power of two from `2 ^ w` on, rounded
down, is its sign. -/
private theorem toInt_div_pow {w : Nat} (x : BitVec w) {k : Nat} (far : w ≤ k) :
    x.toInt / (Nat.cast (2 ^ k) : Int) = if x.toInt < 0 then -1 else 0 := by
  have lo := BitVec.le_toInt x
  have hi := BitVec.toInt_lt (x := x)
  have mono : ((2 ^ (w - 1) : Nat) : Int) ≤ ((2 ^ k : Nat) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  have pos : (0 : Int) < ((2 ^ k : Nat) : Int) := by exact_mod_cast Nat.pow_pos (by decide)
  rw [Int.ediv_eq_iff_of_pos pos]
  simp only [Int.natCast_pow, Int.cast_ofNat_Int] at mono pos ⊢
  split <;> omega

/-- An arithmetic shift to the right by any amount: from the width on, every
bit is the sign. -/
theorem shr_eval : shr.eval x s = .ok (x.sshiftRight s.toNat) := by
  show Except.ok _ = _
  congr 1
  rcases Nat.le_total s.toNat n.val with near | far
  · rw [Nat.min_eq_left near]
  · rw [Nat.min_eq_right far, BitVec.sshiftRight_eq, BitVec.sshiftRight_eq,
      Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow, toInt_div_pow x (Nat.le_refl _),
      toInt_div_pow x far]

end SignedOp

namespace UnOp

variable {a b : Ty}

theorem neg_ok {n : Fin 257} (x r : BitVec n.val) :
    (neg (n := n)).eval x = .ok r ↔ r.toInt = -x.toInt :=
  Integer.exact_ok (.int n) _ r

theorem neg_error {n : Fin 257} (x : BitVec n.val) (e : Failure) :
    (neg (n := n)).eval x = .error e ↔ (Integer.int n).holds (-x.toInt) = false ∧ e = .panic 0x11 :=
  Integer.exact_error (.int n) _ e

/-- A checked conversion succeeds exactly with the same integer. -/
theorem fit_ok (s : Integer a) (t : Integer b) (x : a.denote) (r : b.denote) :
    (fit s t).eval x = .ok r ↔ t.toInt r = s.toInt x :=
  Integer.exact_ok t _ r

theorem fit_error (s : Integer a) (t : Integer b) (x : a.denote) (e : Failure) :
    (fit s t).eval x = .error e ↔ t.holds (s.toInt x) = false ∧ e = .panic 0x11 :=
  Integer.exact_error t _ e

/-- A conversion that wraps keeps every integer the type holds. -/
theorem cast_ok (s : Integer a) (t : Integer b) (x : a.denote) (r : b.denote)
    (h : t.holds (s.toInt x) = true) : (cast s t).eval x = .ok r ↔ t.toInt r = s.toInt x := by
  rw [← Integer.exact_ok]
  simp [eval, Integer.exact, h]

/-- An unsigned integer narrowed keeps its number, or fails from `2 ^ m` on. -/
theorem narrow_ok {n m : Fin 257} (x : BitVec n.val) (r : BitVec m.val) :
    (fit (.uint n) (.uint m)).eval x = .ok r ↔ r.toNat = x.toNat := by
  rw [fit_ok]
  exact Int.ofNat_inj

theorem narrow_error {n m : Fin 257} (x : BitVec n.val) (e : Failure) :
    (fit (.uint n) (.uint m)).eval x = .error e ↔ 2 ^ m.val ≤ x.toNat ∧ e = .panic 0x11 := by
  rw [fit_error]
  have p : ((2 ^ m.val : Nat) : Int) = 2 ^ m.val := by simp
  simp only [Integer.holds, Integer.toInt]
  constructor
  · intro ⟨over, failed⟩
    have over := of_decide_eq_false over
    exact ⟨by omega, failed⟩
  · intro ⟨over, failed⟩
    exact ⟨decide_eq_false (by omega), failed⟩

end UnOp

namespace BinOp

/-- A shift to the left of an unsigned integer by any amount: bounding it
changes nothing. -/
theorem shl_eval {n : Fin 257} (x y : BitVec n.val) : shl.eval x y = .ok (x <<< y.toNat) := by
  simp only [eval, pure, Except.pure, Except.ok.injEq]
  split
  · rfl
  · next far => exact (BitVec.shiftLeft_eq_zero (by omega)).symm

end BinOp
end Omegyu
