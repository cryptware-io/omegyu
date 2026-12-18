import Omegyu.Compile.Law.Wide.Basic

/-!
# Limbs as numbers

A wide integer's words are its limbs, the most significant first
(`Limbs.ofNat`): `value` is the number they make.  Code on limbs often
takes them the least significant first, where `low` is the number.  Both
are proved against `Limbs.ofNat`, so that a law about the number some
leaves make is a law about the words of a value (`Ty.encode`).
-/

namespace Omegyu.Compile.Wide

/-! ## Words -/

theorem toNat_zero : (0 : U256).toNat = 0 := rfl

theorem toNat_one : (1 : U256).toNat = 1 := rfl

theorem zero_iff (x : U256) : x = 0 ↔ x.toNat = 0 := by
  rw [← BitVec.toNat_inj, toNat_zero]

theorem or_eq_zero (x y : U256) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  simp only [zero_iff, BitVec.toNat_or, Nat.or_eq_zero_iff]

theorem lit_eval (c : Ir.Context) (ρ : Ir.Vars) (n : Nat) :
    (lit n).eval c ρ = BitVec.ofNat 256 n := rfl

theorem ofBool_toNat (b : Bool) : (Ir.ofBool b).toNat = if b then 1 else 0 := by
  cases b <;> rfl

theorem ofBool_eq_zero (b : Bool) : Ir.ofBool b = 0 ↔ b = false := by
  cases b <;> decide

theorem pow_succ_width (n : Nat) : 2 ^ (256 * (n + 1)) = 2 ^ (256 * n) * 2 ^ 256 := by
  rw [Nat.mul_succ, Nat.pow_add]

/-! ## Numbers of limbs -/

/-- The number that limbs make, the most significant first. -/
def value : List U256 → Nat
  | [] => 0
  | w :: ws => w.toNat * 2 ^ (256 * ws.length) + value ws

/-- The number that limbs make, the least significant first. -/
def low : List U256 → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 256 * low ws

theorem value_lt : (ws : List U256) → value ws < 2 ^ (256 * ws.length)
  | [] => Nat.two_pow_pos _
  | w :: ws => by
    have hw : w.toNat + 1 ≤ 2 ^ 256 := w.isLt
    have hv := value_lt ws
    rw [value, List.length_cons, pow_succ_width]
    calc w.toNat * 2 ^ (256 * ws.length) + value ws
        < (w.toNat + 1) * 2 ^ (256 * ws.length) := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ 2 ^ 256 * 2 ^ (256 * ws.length) := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (256 * ws.length) * 2 ^ 256 := Nat.mul_comm _ _

theorem low_lt : (ws : List U256) → low ws < 2 ^ (256 * ws.length)
  | [] => Nat.two_pow_pos _
  | w :: ws => by
    have hw := w.isLt
    have hv : low ws + 1 ≤ 2 ^ (256 * ws.length) := low_lt ws
    rw [low, List.length_cons, pow_succ_width]
    calc w.toNat + 2 ^ 256 * low ws
        < 2 ^ 256 * (low ws + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ 2 ^ 256 * 2 ^ (256 * ws.length) := Nat.mul_le_mul_left _ hv
      _ = 2 ^ (256 * ws.length) * 2 ^ 256 := Nat.mul_comm _ _

theorem value_append (ws vs : List U256) :
    value (ws ++ vs) = value ws * 2 ^ (256 * vs.length) + value vs := by
  induction ws with
  | nil => simp [value]
  | cons w ws ih =>
    rw [List.cons_append, value, value, ih, List.length_append, Nat.mul_add, Nat.pow_add,
      Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm (2 ^ (256 * ws.length))]

theorem value_reverse (ws : List U256) : value ws.reverse = low ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.reverse_cons, value_append, ih, low, value, value]
    simp only [List.length_cons, List.length_nil, Nat.mul_zero, Nat.mul_one, Nat.pow_zero,
      Nat.add_zero]
    rw [Nat.add_comm, Nat.mul_comm]

theorem low_reverse (ws : List U256) : low ws.reverse = value ws := by
  rw [← value_reverse, List.reverse_reverse]

theorem value_replicate_zero (n : Nat) : value (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, value, ih, toNat_zero, Nat.zero_mul]

/-- Limbs are zero exactly when each is. -/
theorem value_eq_zero : (ws : List U256) → (value ws = 0 ↔ ∀ w ∈ ws, w = 0)
  | [] => by simp [value]
  | w :: ws => by
    have pos := Nat.two_pow_pos (256 * ws.length)
    rw [value, Nat.add_eq_zero_iff, value_eq_zero ws, Nat.mul_eq_zero, List.forall_mem_cons,
      zero_iff w]
    simp only [Nat.ne_of_gt pos, or_false]

/-- Limbs of a number depend on it modulo the width only. -/
theorem ofNat_mod : (count n : Nat) →
    Limbs.ofNat count (n % 2 ^ (256 * count)) = Limbs.ofNat count n
  | 0, _ => rfl
  | count + 1, n => by
    simp only [Limbs.ofNat, List.cons.injEq]
    constructor
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, pow_succ_width, Nat.mod_mul_right_div_self,
        Nat.mod_mod]
    · rw [← ofNat_mod count (n % _), ← ofNat_mod count n, Nat.mod_mod_of_dvd]
      exact Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem value_ofNat : (count n : Nat) → value (Limbs.ofNat count n) = n % 2 ^ (256 * count)
  | 0, _ => by simp [value, Limbs.ofNat, Nat.mod_one]
  | count + 1, n => by
    rw [Limbs.ofNat, value, Limbs.length_ofNat, value_ofNat count, BitVec.toNat_ofNat,
      pow_succ_width, Nat.mod_mul, Nat.add_comm (n % _), Nat.mul_comm (2 ^ (256 * count))]

theorem ofNat_value (ws : List U256) : Limbs.ofNat ws.length (value ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons, Limbs.ofNat, value, List.cons.injEq]
    constructor
    · apply BitVec.eq_of_toNat_eq
      have := value_lt ws
      rw [BitVec.toNat_ofNat, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt this, Nat.zero_add, Nat.mod_eq_of_lt w.isLt]
    · rw [← ofNat_mod, Nat.add_comm, Nat.add_mul_mod_self_right, ofNat_mod, ih]

/-- Words are the limbs of a number exactly when there are as many and they
make it, modulo the width. -/
theorem eq_ofNat {ws : List U256} {count n : Nat} :
    ws = Limbs.ofNat count n ↔ ws.length = count ∧ value ws = n % 2 ^ (256 * count) := by
  constructor
  · rintro rfl
    exact ⟨Limbs.length_ofNat _ _, value_ofNat _ _⟩
  · rintro ⟨rfl, h⟩
    rw [← ofNat_mod, ← h, ofNat_value]

/-- The words of a wide integer make its number. -/
theorem encode_wide {k : Nat} (x : (Ty.wide k).denote) {ws : List U256} :
    ws = Ty.encode (.wide k) x ↔ ws.length = k + 2 ∧ value ws = x.toNat := by
  show ws = Limbs.ofNat (k + 2) x.toNat ↔ _
  rw [eq_ofNat, Nat.mod_eq_of_lt x.isLt]

/-! ## Words that are zero -/

theorem anyOf_reads {n : Nat} : (es : List Ir.Expr) → (∀ e ∈ es, Reads n e) →
    Reads n (anyOf es)
  | [], _ => Reads.lit n _
  | [e], h => h e (.head _)
  | e :: e' :: es, h =>
    Reads.bin.2 ⟨h e (.head _), anyOf_reads (e' :: es) fun x hx => h x (.tail _ hx)⟩

/-- Words are all zero exactly when `anyOf` is. -/
theorem anyOf_eval (c : Ir.Context) (ρ : Ir.Vars) : (es : List Ir.Expr) →
    ((anyOf es).eval c ρ = 0 ↔ ∀ e ∈ es, e.eval c ρ = 0)
  | [] => by simp [anyOf, lit, Ir.Expr.eval]
  | [e] => by simp [anyOf]
  | e :: e' :: es => by
    show (Ir.Expr.bin .or e (anyOf (e' :: es))).eval c ρ = 0 ↔ _
    rw [Ir.Expr.eval, Ir.Op2.eval, or_eq_zero, anyOf_eval c ρ (e' :: es)]
    simp only [List.mem_cons, forall_eq_or_imp]

end Omegyu.Compile.Wide
