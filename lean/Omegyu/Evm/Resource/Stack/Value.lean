import Omegyu.Evm.Resource.Prague

/-!
# Facts about words on the operand stack

A word can carry a known value, an interval, knowledge of the high
four bytes or a relation to the current return buffer. Old buffer
relations expire on every call. The numeric bounds survive.
Lowering the last aligned offset by one word broke `Holds.align`.
The control passed.
-/

namespace Omegyu.Evm.Gas.Stack

inductive Value where
  | const (v : U256)
  | range (lo hi : Nat)
  | aligned (first last : Nat)
  | header (selector : U256)
  | excluding (shift : Nat) (values : List U256)
  | reply (limit : Nat)
  deriving Repr, Inhabited, DecidableEq

namespace Value

def any : Value := .range 0 (2^256 - 1)

def Holds (bytes : Nat) (x : U256) : Value → Prop
  | .const v => x = v
  | .aligned a b => ∃ i, a ≤ i ∧ i ≤ b ∧ x.toNat = 32 * i
  | .range lo hi => lo ≤ x.toNat ∧ x.toNat ≤ hi
  | .header sig => x >>> 224 = sig
  | .excluding shift vs => x >>> shift ∉ vs
  | .reply limit => x.toNat ≤ bytes ∧ x.toNat ≤ limit

def upper : Value → Nat
  | .const v => v.toNat
  | .aligned _ b => 32 * b
  | .range _ hi | .reply hi => hi
  | .header _ | .excluding .. => 2^256 - 1

def expire : Value → Value
  | .reply n => .range 0 n
  | v => v

variable {bytes : Nat} {x y : U256} {v a b : Value}

theorem unknown (bytes : Nat) (x : U256) : any.Holds bytes x :=
  ⟨Nat.zero_le _, Nat.le_sub_one_of_lt x.isLt⟩

theorem Holds.upper (h : v.Holds bytes x) : x.toNat ≤ v.upper := by
  cases v with
  | const n => exact Nat.le_of_eq (congrArg BitVec.toNat (show x = n from h))
  | range | reply => exact h.2
  | aligned => obtain ⟨_, _, _, _⟩ := h; simp only [Value.upper]; omega
  | header | excluding => exact Nat.le_sub_one_of_lt x.isLt

theorem Holds.expire (h : v.Holds bytes x) (new : Nat) : v.expire.Holds new x := by
  cases v with
  | reply n => exact ⟨Nat.zero_le _, h.2⟩
  | _ => exact h

def unary (f : U256 → U256) : Value → Value
  | .const x => .const (f x)
  | _ => any

def binary (f : U256 → U256 → U256) : Value → Value → Value
  | .const x, .const y => .const (f x y)
  | _, _ => any

theorem Holds.unary (h : a.Holds bytes x) (f : U256 → U256) :
    (a.unary f).Holds bytes (f x) := by
  cases a with
  | const n => exact congrArg f h
  | _ => exact unknown ..

theorem Holds.binary (h : a.Holds bytes x) (k : b.Holds bytes y) (f : U256 → U256 → U256) :
    (a.binary f b).Holds bytes (f x y) := by
  cases a <;> cases b <;> first | exact unknown .. | exact congr (congrArg f h) k

def shr : Value → Value → Value
  | .const n, .header sig => if n.toNat = 224 then .const sig else any
  | .const n, .excluding shift vs => if n.toNat = shift then .excluding 0 vs else any
  | a, b => a.binary (fun n x => x >>> n.toNat) b

theorem Holds.shr (h : a.Holds bytes x) (k : b.Holds bytes y) :
    (a.shr b).Holds bytes (y >>> x.toNat) := by
  cases a <;> cases b <;> try exact h.binary k (fun n x => x >>> n.toNat)
  all_goals
    obtain rfl : x = _ := h
    rw [Value.shr]
    split
    · rename_i eq
      rw [eq]
      first | exact k | simpa [Value.Holds] using k
    · exact unknown ..

def flag (b : Bool) : U256 := if b then 1 else 0

/-- A known exclusion rules out equality even when the other values
of a word span the entire input range. -/
def apart : Value → Value → Bool
  | .const c, .excluding 0 vs | .excluding 0 vs, .const c => decide (c ∈ vs)
  | _, _ => false

theorem Holds.apart (h : a.Holds bytes x) (k : b.Holds bytes y) (yes : a.apart b) :
    x ≠ y := by
  intro eq
  subst y
  unfold Value.apart at yes
  split at yes <;> simp_all [Holds]

def equal (a b : Value) : Value :=
  if a.apart b then .const 0 else a.binary (fun i j => flag (i == j)) b

theorem Holds.equal (h : a.Holds bytes x) (k : b.Holds bytes y) :
    (a.equal b).Holds bytes (flag (x == y)) := by
  unfold Value.equal
  split
  · rename_i yes
    simp [flag, Holds, h.apart k yes]
  · exact h.binary k _

def positive : Value := .range 1 (2^256 - 1)

theorem nonzero (ne : x ≠ 0) : positive.Holds bytes x := by
  refine ⟨?_, Nat.le_sub_one_of_lt x.isLt⟩
  exact Nat.pos_of_ne_zero (fun zero => ne (BitVec.eq_of_toNat_eq zero))

def bitxor (a b : Value) : Value :=
  if a.apart b then positive else a.binary (· ^^^ ·) b

theorem Holds.bitxor (h : a.Holds bytes x) (k : b.Holds bytes y) :
    (a.bitxor b).Holds bytes (x ^^^ y) := by
  unfold Value.bitxor
  split
  · exact nonzero (mt BitVec.xor_eq_zero_iff.mp (h.apart k (by assumption)))
  · exact h.binary k _

def lower : Value → Nat
  | .const v => v.toNat
  | .aligned a _ => 32 * a
  | .range lo _ => lo
  | _ => 0

theorem Holds.lower (h : v.Holds bytes x) : v.lower ≤ x.toNat := by
  cases v with
  | const n => exact Nat.le_of_eq (congrArg BitVec.toNat (show x = n from h).symm)
  | range => exact h.1
  | aligned => obtain ⟨_, _, _, _⟩ := h; simp only [Value.lower]; omega
  | header | excluding | reply => exact Nat.zero_le _

def bitor : Value → Value → Value
  | .const i, .const j => .const (i ||| j)
  | a, b => if 0 < max a.lower b.lower then positive else any

theorem Holds.bitor (h : a.Holds bytes x) (k : b.Holds bytes y) :
    (a.bitor b).Holds bytes (x ||| y) := by
  unfold Value.bitor
  split
  · exact congr (congrArg (fun i j : U256 => i ||| j) (show x = _ from h)) (show y = _ from k)
  split
  · apply nonzero
    intro zero
    obtain ⟨rfl, rfl⟩ := BitVec.or_eq_zero_iff.mp zero
    have ha : a.lower ≤ 0 := h.lower
    have hb : b.lower ≤ 0 := k.lower
    omega
  · exact unknown ..

/-- Singleton intervals retain literal addresses and jump targets. -/
def interval (lo hi : Nat) : Value :=
  if lo = hi then .const (BitVec.ofNat 256 lo) else .range lo hi

theorem inside {lo hi : Nat} (low : lo ≤ x.toNat) (high : x.toNat ≤ hi) :
    (interval lo hi).Holds bytes x := by
  unfold interval
  split
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
    omega
  · exact ⟨low, high⟩

def lt (a b : Value) : Value :=
  if b.upper ≤ a.lower then .const 0
  else if a.upper < b.lower then .const 1 else .range 0 1

theorem Holds.lt (h : a.Holds bytes x) (k : b.Holds bytes y) :
    (a.lt b).Holds bytes (flag (x < y)) := by
  have := h.lower
  have := h.upper
  have := k.lower
  have := k.upper
  unfold Value.lt
  split
  · have no : ¬x < y := by rw [BitVec.lt_def]; omega
    simp only [flag, no, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  split
  · have yes : x < y := by rw [BitVec.lt_def]; omega
    simp only [flag, yes, decide_true, ↓reduceIte]
    rfl
  unfold flag
  split <;> exact ⟨Nat.zero_le _, by decide⟩

def iszero (a : Value) : Value := a.lt (.const 1)

theorem Holds.iszero (h : a.Holds bytes x) :
    a.iszero.Holds bytes (flag (x == 0)) := by
  have k : (Value.const 1).Holds bytes 1 := rfl
  have eq : (x == 0) = decide (x < 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, BitVec.lt_def]
    constructor
    · intro eq; rw [eq]; decide
    · intro lt
      apply BitVec.eq_of_toNat_eq
      change x.toNat < 1 at lt
      change x.toNat = 0
      omega
  rw [eq]
  exact h.lt k

/-- Track arithmetic only while it remains in one word. For wrapping
literal computations, ordinary constant folding is still exact. -/
def add (a b : Value) : Value :=
  if a.upper + b.upper < 2^256 then interval (a.lower + b.lower) (a.upper + b.upper)
  else a.binary (· + ·) b

theorem Holds.add (h : a.Holds bytes x) (k : b.Holds bytes y) :
    (a.add b).Holds bytes (x + y) := by
  unfold Value.add
  split
  · rename_i fits
    have high := Nat.add_le_add h.upper k.upper
    apply inside <;> rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt high fits)]
    · exact Nat.add_le_add h.lower k.lower
    · exact high
  · exact h.binary k _

def sub (a b : Value) : Value :=
  if b.upper ≤ a.lower then interval (a.lower - b.upper) (a.upper - b.lower)
  else if a.apart b then positive else a.binary (· - ·) b

theorem Holds.sub (h : a.Holds bytes x) (k : b.Holds bytes y) :
    (a.sub b).Holds bytes (x - y) := by
  unfold Value.sub
  split
  · have := h.lower
    have := h.upper
    have := k.lower
    have := k.upper
    have le : y ≤ x := by rw [BitVec.le_def]; omega
    apply inside <;> rw [BitVec.toNat_sub_of_le le] <;> omega
  · split
    · apply nonzero
      intro zero
      have eq := BitVec.sub_add_cancel x y
      rw [zero] at eq
      change 0#256 + y = x at eq
      rw [BitVec.zero_add] at eq
      exact h.apart k (by assumption) eq.symm
    · exact h.binary k _

def shl (a b : Value) : Value :=
  match a with
  | .const n =>
    if n.toNat < 256 then
      if b.upper <<< n.toNat < 2^256 then interval (b.lower <<< n.toNat) (b.upper <<< n.toNat)
      else b.unary (· <<< n.toNat)
    else .const 0
  | _ => any

theorem Holds.shl (h : a.Holds bytes x) (k : b.Holds bytes y) :
    (a.shl b).Holds bytes (if x.toNat < 256 then y <<< x.toNat else 0) := by
  cases a <;> try exact unknown ..
  rename_i n
  change x = n at h
  subst n
  rw [Value.shl]
  split
  · split
    · rename_i fits
      have high : y.toNat <<< x.toNat ≤ b.upper <<< x.toNat := by
        simp only [Nat.shiftLeft_eq]; exact Nat.mul_le_mul_right _ k.upper
      apply inside <;> rw [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt high fits)]
      · simp only [Nat.shiftLeft_eq]; exact Nat.mul_le_mul_right _ k.lower
      · exact high
    · exact k.unary _
  · rfl

/-- Keep small sets of word-aligned offsets precise. A range of up to eight
words includes every fixed-width Prague precompile reply, even on failure.
Larger intervals keep the same bounds without creating extra states. -/
def align (v : Value) : Value :=
  let lo := v.lower / 32
  let hi := v.upper / 32
  if lo < hi ∧ hi ≤ lo + 8 then .aligned lo hi
  else interval (32 * lo) (32 * hi)

theorem Holds.align (h : v.Holds bytes x) :
    v.align.Holds bytes (x &&& (~~~(31 : U256))) := by
  have shift : (~~~(31 : U256)) = BitVec.allOnes 256 <<< 5 := by decide
  rw [shift, ← BitVec.shiftLeft_ushiftRight]
  have whole : (x >>> 5 <<< 5).toNat = 32 * (x.toNat / 32) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, show 2 ^ 5 = 32 by rfl, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
    omega
  have lo := h.lower
  have hi := h.upper
  unfold Value.align
  dsimp only
  split
  · exact ⟨x.toNat / 32, by omega, by omega, whole⟩
  · apply inside <;> omega

def mask : Value → Value → Value
  | .const i, .const j => .const (i &&& j)
  | a, b =>
    if a = .const (~~~31) then b.align
    else if b = .const (~~~31) then a.align
    else .range 0 (min a.upper b.upper)

theorem Holds.mask (h : a.Holds bytes x) (k : b.Holds bytes y) :
    (a.mask b).Holds bytes (x &&& y) := by
  unfold Value.mask
  split
  · exact congr (congrArg (fun i j : U256 => i &&& j) (show x = _ from h)) (show y = _ from k)
  split
  · subst a
    rw [BitVec.and_comm, show x = ~~~31 from h]
    exact k.align
  split
  · subst b
    rw [show y = ~~~31 from k]
    exact h.align
  refine ⟨Nat.zero_le _, ?_⟩
  rw [BitVec.toNat_and]
  exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left h.upper, Nat.le_trans Nat.and_le_right k.upper⟩

def mul (a b : Value) : Value :=
  if a.upper * b.upper < 2^256 then interval (a.lower * b.lower) (a.upper * b.upper)
  else a.binary (· * ·) b

theorem Holds.mul (h : a.Holds bytes x) (k : b.Holds bytes y) :
    (a.mul b).Holds bytes (x * y) := by
  unfold Value.mul
  split
  · rename_i fits
    have high := Nat.mul_le_mul h.upper k.upper
    apply inside <;> rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt high fits)]
    · exact Nat.mul_le_mul h.lower k.lower
    · exact high
  · exact h.binary k _

end Value

end Omegyu.Evm.Gas.Stack
