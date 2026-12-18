import Omegyu.Compile.Law.Lower.Arith
import Omegyu.Compile.Law.Signed.Leaves
import Omegyu.Compile.Law.Wide.Sum

/-!
# Products, quotients, wrapping, bits and shifts on words

The code `binOp` makes of the other operations on unsigned integers of one
word computes the source's value, or panics as the source fails: a
checked product with `0x11` exactly when it is out of range, a quotient
and a remainder with `0x12` for a zero divisor.  Wrapping operations,
bitwise ones and shifts cannot fail; their word is the result's.  An
address and an unsigned integer of 160 bits, and a boolean and an
unsigned integer, have the same word (`unOp`), except for a boolean as an
unsigned integer of no bits, whose value is 0.

Mutations the proofs reject, on 2026-12-13, each made to a copy of
`binOp` or `unOp` with the proof's text unchanged (the copy unchanged
passes):

| Change | Rejected by |
|---|---|
| the wide product's check drops `iszero x` (`0 * y` panics) | `mul_sat` |
| a zero divisor continues and a nonzero one panics (arms swapped) | `div_sat` |
| a left shift shifts the amount by the value (`.shl x y`) | `shl_sat` |
| a boolean as an integer is negated (`iszero` of its word) | `boolToUint_sat` |
-/

namespace Omegyu.Compile.Sim

open LowerM

theorem Reads.mask {n k : Nat} {e : Ir.Expr} (r : Reads n [e]) : Reads n [mask k e] := by
  unfold Compile.mask
  split
  · exact Reads.bin r (Reads.lit n _)
  · exact r

/-- A word is the word of an unsigned integer with its number. -/
theorem word_eq {n : Fin 257} {w : U256} {v : BitVec n.val} (same : w.toNat = v.toNat) :
    w = wordOf (.uint n) v :=
  BitVec.eq_of_toNat_eq (by rw [toNat_wordOf_uint]; exact same)

theorem run_let (c : Ir.Context) (v : Ir.Var) (e : Ir.Expr) (rest : Ir.Code) (s : Ir.Scope)
    (m : Ir.Machine) :
    (Ir.Code.let_ v e rest).run c s m =
      rest.run c { s with vars := s.vars.set v (e.eval c s.vars) } m := rfl

/-- A branch to a panic when the condition is zero. -/
theorem run_guard (c : Ir.Context) (cond : Ir.Expr) (k : Nat) (rest : Ir.Code) (s : Ir.Scope)
    (m : Ir.Machine) :
    (Ir.Code.branch cond rest (.panic k)).run c s m =
      if cond.eval c s.vars ≠ 0 then rest.run c s m else .reverted (Ir.panicData k) := rfl

/-- A quotient by the first factor gives back the second exactly when the
product did not wrap. -/
theorem div_product {a b M : Nat} (pos : 0 < a) (big : 0 < M) :
    a * b % M / a = b ↔ a * b < M := by
  constructor
  · intro same
    have le := Nat.div_mul_le_self (a * b % M) a
    rw [same] at le
    have lt := Nat.mod_lt (a * b) big
    rw [Nat.mul_comm b a] at le
    generalize a * b = p at le lt ⊢
    generalize p % M = r at le lt ⊢
    omega
  · intro fits
    rw [Nat.mod_eq_of_lt fits, Nat.mul_div_cancel_left b pos]

/-- Solidity's test of a full-width product: the first factor is zero, or
the product divided by it is the second. -/
theorem product_check (A B : U256) :
    Ir.Op2.eval .or (Ir.Op1.eval .iszero A) (Ir.Op2.eval .eq (Ir.Op2.eval .div (A * B) A) B)
      ≠ 0 ↔ A.toNat * B.toNat < 2 ^ 256 := by
  simp only [Ir.Op2.eval, Ir.Op1.eval, Wide.ofBool_or, ofBool_ne_zero, Bool.or_eq_true,
    beq_iff_eq]
  by_cases zero : A = 0
  · subst zero
    simp
  · have pos : 0 < A.toNat := by
      rcases Nat.eq_zero_or_pos A.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) zero
      · exact h
    simp only [zero, false_or, ↓reduceIte]
    rw [← BitVec.toNat_inj, BitVec.toNat_udiv, BitVec.toNat_mul]
    exact div_product pos (by decide)

theorem eval_mul {n : Fin 257} (a b : BitVec n.val) : (BinOp.mul (n := n)).eval a b =
    if a.toNat * b.toNat < 2 ^ n.val then .ok (a * b) else .error (.panic 0x11) := rfl

theorem eval_div {n : Fin 257} (a b : BitVec n.val) : (BinOp.div (n := n)).eval a b =
    if b = 0 then .error (.panic 0x12) else .ok (a / b) := rfl

theorem eval_mod {n : Fin 257} (a b : BitVec n.val) : (BinOp.mod (n := n)).eval a b =
    if b = 0 then .error (.panic 0x12) else .ok (a % b) := rfl

theorem wordOf_eq_zero {n : Fin 257} (v : BitVec n.val) : wordOf (.uint n) v = 0 ↔ v = 0 := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, toNat_wordOf_uint]
  simp

namespace Setting

variable {S : Setting}

/-- An operation that cannot fail, whose result's word an expression
computes from the source variables. -/
theorem word_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {τ : Ty} (word : τ.word = true)
    {use : Use} {P : τ.denote → State → Prop}
    {K : τ.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K)
    {e : Ir.Expr} (reads : Reads g.nextVar [e]) (v : τ.denote)
    (eval : ∀ ρ m, Env S.c Γ ρ m S.floor → e.eval S.c ρ = wordOf τ v) :
    Sat (use [e]) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ w, (Except.ok v : Except Failure τ.denote) = .ok w → P w st)
        fun st => (Except.ok v : Except Failure τ.denote).bind (K · st) :=
  (ok.apply reads (v := v) fun ρ m env => (rep_word word).mpr ⟨_, rfl, eval ρ m env⟩).mono
    fun _ _ runs => runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl

section
variable {Γ : Pairs Ty.denote Words} {g : Lowering} {n : Fin 257} {a b : BitVec n.val}
  {x y : Ir.Expr} {use : Use} {P : (Ty.uint n).denote → State → Prop}
  {K : (Ty.uint n).denote → State → Except Failure (S.β × State)}

theorem wrapAdd_sat (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.wrapAdd (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (BinOp.wrapAdd (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.wrapAdd (n := n)).eval a b).bind (K · st) :=
  word_sat rfl ok (Reads.mask (Reads.bin (below.word mx) (below.word my))) (a + b)
    fun ρ m env => word_eq (by
      rw [Signed.mask_toNat]
      simp only [Ir.Expr.eval, Ir.Op2.eval, env.word rfl mx, env.word rfl my,
        BitVec.toNat_add, toNat_wordOf_uint]
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)))

theorem wrapMul_sat (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.wrapMul (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (BinOp.wrapMul (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.wrapMul (n := n)).eval a b).bind (K · st) :=
  word_sat rfl ok (Reads.mask (Reads.bin (below.word mx) (below.word my))) (a * b)
    fun ρ m env => word_eq (by
      rw [Signed.mask_toNat]
      simp only [Ir.Expr.eval, Ir.Op2.eval, env.word rfl mx, env.word rfl my,
        BitVec.toNat_mul, toNat_wordOf_uint]
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)))

/-- A difference modulo a power of two that divides the modulus. -/
theorem sub_mod_dvd {a b M N : Nat} (hb : b < N) (dvd : N ∣ M) (pos : 0 < N) (le : N ≤ M) :
    (M - b + a) % M % N = (N - b + a) % N := by
  rw [Nat.mod_mod_of_dvd _ dvd]
  obtain ⟨q, rfl⟩ := dvd
  have q1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; omega
    · exact h
  have split : N * q - b + a = N * (q - 1) + (N - b + a) := by
    have : N * q = N * (q - 1) + N := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel q1]
    omega
  rw [split, Nat.mul_add_mod]

theorem wrapSub_sat (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.wrapSub (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (BinOp.wrapSub (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.wrapSub (n := n)).eval a b).bind (K · st) :=
  word_sat rfl ok (Reads.mask (Reads.bin (below.word mx) (below.word my))) (a - b)
    fun ρ m env => word_eq (by
      rw [Signed.mask_toNat]
      simp only [Ir.Expr.eval, Ir.Op2.eval, env.word rfl mx, env.word rfl my,
        BitVec.toNat_sub, toNat_wordOf_uint]
      have := n.isLt
      exact sub_mod_dvd b.isLt (Nat.pow_dvd_pow 2 (by omega)) (Nat.two_pow_pos _)
        (Nat.pow_le_pow_right (by omega) (by omega)))

theorem bitAnd_sat (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.bitAnd (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (BinOp.bitAnd (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.bitAnd (n := n)).eval a b).bind (K · st) :=
  word_sat rfl ok (Reads.bin (below.word mx) (below.word my)) (a &&& b) fun ρ m env =>
    word_eq (by simp only [Ir.Expr.eval, Ir.Op2.eval, env.word rfl mx, env.word rfl my,
      BitVec.toNat_and, toNat_wordOf_uint])

theorem bitOr_sat (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.bitOr (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (BinOp.bitOr (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.bitOr (n := n)).eval a b).bind (K · st) :=
  word_sat rfl ok (Reads.bin (below.word mx) (below.word my)) (a ||| b) fun ρ m env =>
    word_eq (by simp only [Ir.Expr.eval, Ir.Op2.eval, env.word rfl mx, env.word rfl my,
      BitVec.toNat_or, toNat_wordOf_uint])

theorem bitXor_sat (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.bitXor (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (BinOp.bitXor (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.bitXor (n := n)).eval a b).bind (K · st) :=
  word_sat rfl ok (Reads.bin (below.word mx) (below.word my)) (a ^^^ b) fun ρ m env =>
    word_eq (by simp only [Ir.Expr.eval, Ir.Op2.eval, env.word rfl mx, env.word rfl my,
      BitVec.toNat_xor, toNat_wordOf_uint])

theorem shr_sat (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.shr (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (BinOp.shr (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.shr (n := n)).eval a b).bind (K · st) :=
  word_sat rfl ok (Reads.bin (below.word my) (below.word mx)) (a >>> b.toNat) fun ρ m env =>
    word_eq (by simp only [Ir.Expr.eval, Ir.Op2.eval, env.word rfl mx, env.word rfl my,
      BitVec.toNat_ushiftRight, toNat_wordOf_uint])

/-- A shift to the left modulo `2 ^ n`, by the word's shift and a mask. -/
theorem shl_mod {a n k : Nat} (le : n ≤ 256) :
    (if k < 256 then a * 2 ^ k % 2 ^ 256 else 0) % 2 ^ n =
      if k < n then a * 2 ^ k % 2 ^ n else 0 := by
  have dvd := Nat.pow_dvd_pow 2 le
  by_cases kn : k < n
  · simp only [show k < 256 by omega, kn, ↓reduceIte, Nat.mod_mod_of_dvd _ dvd]
  · simp only [kn, ↓reduceIte]
    split
    · rw [Nat.mod_mod_of_dvd _ dvd]
      exact Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _))
    · rfl

theorem shl_sat (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.shl (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (BinOp.shl (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.shl (n := n)).eval a b).bind (K · st) :=
  word_sat rfl ok (Reads.mask (Reads.bin (below.word my) (below.word mx)))
    (if b.toNat < n.val then a <<< b.toNat else 0) fun ρ m env => word_eq (by
      rw [Signed.mask_toNat]
      simp only [Ir.Expr.eval, Ir.Op2.eval, env.word rfl mx, env.word rfl my,
        toNat_wordOf_uint]
      have := n.isLt
      have shifted := shl_mod (a := a.toNat) (k := b.toNat) (n := n.val) (by omega)
      by_cases k256 : b.toNat < 256 <;> by_cases kn : b.toNat < n.val <;>
        simp only [k256, kn, ↓reduceIte, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          toNat_wordOf_uint] at shifted ⊢ <;> first | exact shifted | simp | omega)

theorem div_sat (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.div (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (BinOp.div (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.div (n := n)).eval a b).bind (K · st) := by
  simp only [binOp]
  refine named_sat (pre := []) (post := []) my below fun y' g₁ le₁ below₁ => ?_
  refine Sat.bind ?_
  have reads : Reads g₁.nextVar [.bin .div x y'] :=
    Reads.bin (below₁.word (List.mem_cons_of_mem _ mx)) (below₁.word List.mem_cons_self)
  refine ((ok.weaken (Γ' := ⟨.uint n, b, [] ++ [y']⟩ :: Γ)
    fun p mem => List.mem_cons_of_mem _ mem) [.bin .div x y'] _ le₁ reads).mono
    fun code g₂ runs => Sat.pure' ?_
  intro bound s st m env heap world hold scope
  have ex : x.eval S.c s.vars = wordOf (.uint n) a := env.word rfl (List.mem_cons_of_mem _ mx)
  have ey : y'.eval S.c s.vars = wordOf (.uint n) b := env.word rfl List.mem_cons_self
  rw [run_guard, ey, eval_div]
  by_cases zero : b = 0
  · simp only [zero, ↓reduceIte, (wordOf_eq_zero (0 : BitVec n.val)).mpr rfl, ne_eq,
      not_true_eq_false]
    exact final_panic _ _
  · have nz : wordOf (.uint n) b ≠ 0 := fun h => zero ((wordOf_eq_zero b).mp h)
    have quot : (Ir.Expr.bin .div x y').eval S.c s.vars = wordOf (.uint n) (a / b) := by
      simp only [Ir.Expr.eval, Ir.Op2.eval, ex, ey, nz, ↓reduceIte]
      apply word_eq
      rw [BitVec.toNat_udiv, BitVec.toNat_udiv, toNat_wordOf_uint, toNat_wordOf_uint]
    simp only [nz, zero, ne_eq, not_false_eq_true, ↓reduceIte]
    exact runs (a / b) bound s st m (env.known rfl quot) heap world
      (hold _ (by rw [eval_div, ite_eq_right zero])) scope

theorem mod_sat (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.mod (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (BinOp.mod (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.mod (n := n)).eval a b).bind (K · st) := by
  simp only [binOp]
  refine named_sat (pre := []) (post := []) my below fun y' g₁ le₁ below₁ => ?_
  refine Sat.bind ?_
  have reads : Reads g₁.nextVar [.bin .mod x y'] :=
    Reads.bin (below₁.word (List.mem_cons_of_mem _ mx)) (below₁.word List.mem_cons_self)
  refine ((ok.weaken (Γ' := ⟨.uint n, b, [] ++ [y']⟩ :: Γ)
    fun p mem => List.mem_cons_of_mem _ mem) [.bin .mod x y'] _ le₁ reads).mono
    fun code g₂ runs => Sat.pure' ?_
  intro bound s st m env heap world hold scope
  have ex : x.eval S.c s.vars = wordOf (.uint n) a := env.word rfl (List.mem_cons_of_mem _ mx)
  have ey : y'.eval S.c s.vars = wordOf (.uint n) b := env.word rfl List.mem_cons_self
  rw [run_guard, ey, eval_mod]
  by_cases zero : b = 0
  · simp only [zero, ↓reduceIte, (wordOf_eq_zero (0 : BitVec n.val)).mpr rfl, ne_eq,
      not_true_eq_false]
    exact final_panic _ _
  · have nz : wordOf (.uint n) b ≠ 0 := fun h => zero ((wordOf_eq_zero b).mp h)
    have rem : (Ir.Expr.bin .mod x y').eval S.c s.vars = wordOf (.uint n) (a % b) := by
      simp only [Ir.Expr.eval, Ir.Op2.eval, ex, ey, nz, ↓reduceIte]
      apply word_eq
      rw [BitVec.toNat_umod, BitVec.toNat_umod, toNat_wordOf_uint, toNat_wordOf_uint]
    simp only [nz, zero, ne_eq, not_false_eq_true, ↓reduceIte]
    exact runs (a % b) bound s st m (env.known rfl rem) heap world
      (hold _ (by rw [eval_mod, ite_eq_right zero])) scope

theorem mul_sat (mx : ⟨.uint n, a, [x]⟩ ∈ Γ) (my : ⟨.uint n, b, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.mul (n := n)) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (BinOp.mul (n := n)).eval a b = .ok v → P v st)
        fun st => ((BinOp.mul (n := n)).eval a b).bind (K · st) := by
  have isLt := a.isLt
  have isLt' := b.isLt
  have hx := toNat_wordOf_uint a
  have hy := toNat_wordOf_uint b
  have small : 2 ^ n.val ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) (by omega)
  have limit : (BitVec.ofNat 256 (2 ^ n.val - 1)).toNat = 2 ^ n.val - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [binOp]
  split
  · next narrow =>
    have pow : 2 ^ n.val ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) narrow
    have prod : a.toNat * b.toNat < 2 ^ 256 :=
      calc a.toNat * b.toNat < 2 ^ 128 * 2 ^ 128 := Nat.mul_lt_mul'' (by omega) (by omega)
        _ = 2 ^ 256 := by rw [← Nat.pow_add]
    refine Sat.bind (Sat.freshVar' ?_)
    refine Sat.bind ?_
    refine (ok [.var g.nextVar] _ (le_fresh g) (Reads.var (Nat.lt_succ_self _))).mono
      fun code g₃ runs => Sat.pure' ?_
    intro bound s st m env heap world hold scope
    have ex : x.eval S.c s.vars = wordOf (.uint n) a := env.word rfl mx
    have ey : y.eval S.c s.vars = wordOf (.uint n) b := env.word rfl my
    simp only [Ir.Code.run, Ir.Expr.eval, Ir.Op2.eval, ex, ey, Ir.Vars.set, ↓reduceIte,
      ofBool_ne_zero, decide_eq_true_eq, eval_mul, lit]
    have total : (wordOf (.uint n) a * wordOf (.uint n) b).toNat = a.toNat * b.toNat := by
      rw [BitVec.toNat_mul, hx, hy, Nat.mod_eq_of_lt prod]
    by_cases fits : a.toNat * b.toNat < 2 ^ n.val
    · have inRange :
          ¬ BitVec.ofNat 256 (2 ^ n.val - 1) < wordOf (.uint n) a * wordOf (.uint n) b := by
        rw [BitVec.lt_def, total, limit]
        omega
      have product : wordOf (.uint n) (a * b) = wordOf (.uint n) a * wordOf (.uint n) b := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_wordOf_uint, BitVec.toNat_mul, Nat.mod_eq_of_lt fits, total]
      simp only [inRange, ↓reduceIte, fits]
      have env' := Env.fresh env below (τ := .uint n) rfl (a * b)
      rw [product] at env'
      exact runs (a * b) bound _ st m env' heap world
        (hold _ (by rw [eval_mul, ite_eq_left fits])) scope
    · have outOfRange :
          BitVec.ofNat 256 (2 ^ n.val - 1) < wordOf (.uint n) a * wordOf (.uint n) b := by
        rw [BitVec.lt_def, total, limit]
        omega
      simp only [outOfRange, ↓reduceIte, fits]
      exact final_panic _ _
  · next wide =>
    refine named_sat (pre := []) (post := []) mx below fun x' g₁ le₁ below₁ => ?_
    refine named_sat (pre := []) (post := []) (List.mem_cons_of_mem _ my) below₁
      fun y' g₂ le₂ below₂ => ?_
    refine Sat.bind (Sat.freshVar' ?_)
    refine Sat.bind ?_
    refine ((ok.weaken (Γ' := ⟨.uint n, b, [] ++ [y']⟩ :: ⟨.uint n, a, [] ++ [x']⟩ :: Γ)
      fun p mem => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)) [.var g₂.nextVar] _
      ((le₁.trans le₂).trans (le_fresh g₂)) (Reads.var (Nat.lt_succ_self _))).mono
      fun code g₃ runs => Sat.pure' ?_
    intro bound s st m env heap world hold scope
    have memx : ⟨.uint n, a, [x']⟩ ∈ (⟨.uint n, b, [] ++ [y']⟩ ::
        ⟨.uint n, a, [] ++ [x']⟩ :: Γ : Pairs Ty.denote Words) :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have memy : ⟨.uint n, b, [y']⟩ ∈ (⟨.uint n, b, [] ++ [y']⟩ ::
        ⟨.uint n, a, [] ++ [x']⟩ :: Γ : Pairs Ty.denote Words) := List.mem_cons_self
    obtain ⟨A, hA⟩ : ∃ A, wordOf (.uint n) a = A := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, wordOf (.uint n) b = B := ⟨_, rfl⟩
    have env₁ := env.set below₂ (Nat.le_refl _) (A * B)
    have ex : x'.eval S.c s.vars = A := (env.word rfl memx).trans hA
    have ey : y'.eval S.c s.vars = B := (env.word rfl memy).trans hB
    have ex' : x'.eval S.c (s.vars.set g₂.nextVar (A * B)) = A := (env₁.word rfl memx).trans hA
    have ey' : y'.eval S.c (s.vars.set g₂.nextVar (A * B)) = B := (env₁.word rfl memy).trans hB
    have hx' : A.toNat = a.toNat := by rw [← hA]; exact hx
    have hy' : B.toNat = b.toNat := by rw [← hB]; exact hy
    have total : (A * B).toNat = a.toNat * b.toNat % 2 ^ 256 := by
      rw [BitVec.toNat_mul, hx', hy']
    have mulw : Ir.Op2.eval .mul A B = A * B := rfl
    rw [run_let, run_guard]
    simp only [Ir.Expr.eval, ex, ey, mulw, ex', ey', Ir.Vars.set, ↓reduceIte, product_check, hx',
      hy', eval_mul]
    by_cases fits : a.toNat * b.toNat < 2 ^ n.val
    · have whole : a.toNat * b.toNat < 2 ^ 256 := Nat.lt_of_lt_of_le fits small
      have product : wordOf (.uint n) (a * b) = A * B := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_wordOf_uint, BitVec.toNat_mul, Nat.mod_eq_of_lt fits, total,
          Nat.mod_eq_of_lt whole]
      have env' := Env.fresh env below₂ (τ := .uint n) rfl (a * b)
      rw [product] at env'
      have go := runs (a * b) bound { s with vars := s.vars.set g₂.nextVar (A * B) } st m env'
        heap world
        (hold _ (by rw [eval_mul, ite_eq_left fits])) scope
      simp only [whole, fits, ↓reduceIte]
      split
      · next lt =>
        have inRange : ¬ BitVec.ofNat 256 (2 ^ n.val - 1) < A * B := by
          rw [BitVec.lt_def, total, limit, Nat.mod_eq_of_lt whole]
          omega
        rw [run_check]
        simp only [Ir.Expr.eval, Ir.Op2.eval, Ir.Vars.set, ↓reduceIte, lit, ofBool_ne_zero,
          decide_eq_true_eq, inRange]
        exact go
      · exact go
    · simp only [fits, ↓reduceIte]
      split
      · next whole =>
        have lt : n.val < 256 := by
          rcases Nat.lt_or_ge n.val 256 with h | h
          · exact h
          · exact absurd (Nat.lt_of_lt_of_le whole (Nat.pow_le_pow_right (by omega) h)) fits
        have outOfRange : BitVec.ofNat 256 (2 ^ n.val - 1) < A * B := by
          rw [BitVec.lt_def, total, limit, Nat.mod_eq_of_lt whole]
          omega
        simp only [lt, ↓reduceIte]
        rw [run_check]
        simp only [Ir.Expr.eval, Ir.Op2.eval, Ir.Vars.set, ↓reduceIte, lit, ofBool_ne_zero,
          decide_eq_true_eq, outOfRange]
        exact final_panic _ _
      · exact final_panic _ _

end

/-! ### Conversions that keep the word -/

theorem addressToUint_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {u : Ty.address.denote}
    {xs : List Ir.Expr} (mx : ⟨.address, u, xs⟩ ∈ Γ) (below : Below Γ g.nextVar) {use : Use}
    {P : Ty.u160.denote → State → Prop}
    {K : Ty.u160.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (unOp .addressToUint xs use) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, UnOp.addressToUint.eval u = .ok v → P v st)
        fun st => (UnOp.addressToUint.eval u).bind (K · st) :=
  (ok.apply (below _ mx) (v := u) fun _ _ env => env _ mx).mono fun _ _ runs =>
    runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl

theorem uintToAddress_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {u : Ty.u160.denote}
    {xs : List Ir.Expr} (mx : ⟨.u160, u, xs⟩ ∈ Γ) (below : Below Γ g.nextVar) {use : Use}
    {P : Ty.address.denote → State → Prop}
    {K : Ty.address.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (unOp .uintToAddress xs use) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, UnOp.uintToAddress.eval u = .ok v → P v st)
        fun st => (UnOp.uintToAddress.eval u).bind (K · st) :=
  (ok.apply (below _ mx) (v := u) fun _ _ env => env _ mx).mono fun _ _ runs =>
    runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl

/-- A boolean as an unsigned integer: its word, or `0` at no bits, where
the source's value is 0 for both booleans. -/
theorem boolToUint_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {n : Fin 257}
    {u : Bool} {xs : List Ir.Expr} (mx : ⟨.bool, u, xs⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {use : Use} {P : (Ty.uint n).denote → State → Prop}
    {K : (Ty.uint n).denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (unOp (.boolToUint (n := n)) xs use) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (UnOp.boolToUint (n := n)).eval u = .ok v → P v st)
        fun st => ((UnOp.boolToUint (n := n)).eval u).bind (K · st) := by
  show Sat (if n.val = 0 then use [lit 0] else use xs) g _
  by_cases zero : n.val = 0
  · rw [ite_eq_left zero]
    refine (ok.apply (Reads.lit _ _) (v := if u then 1#n.val else 0#n.val)
      fun _ _ _ => ?_).mono fun _ _ runs => runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
    rw [Rep, leaves_word rfl]
    show [BitVec.ofNat 256 0] = [(if u then 1#n.val else 0#n.val).setWidth 256]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have lt := (if u then 1#n.val else 0#n.val).isLt
    have one : 2 ^ n.val = 1 := by rw [zero]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, BitVec.toNat_setWidth]
    omega
  rw [ite_eq_right zero]
  have pos : 0 < n.val := Nat.pos_of_ne_zero zero
  refine (ok.apply (below _ mx) (v := if u then 1#n.val else 0#n.val) fun _ _ env => ?_).mono
    fun _ _ runs => runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
  have rep := env _ mx
  rw [Rep, leaves_word rfl] at rep ⊢
  rw [rep]
  have one : 1 < 2 ^ n.val := Nat.one_lt_two_pow (by omega)
  cases u
  · show [if false = true then 1 else 0] = [(0#n.val).setWidth 256]
    simp
  · show [if true = true then 1 else 0] = [(1#n.val).setWidth 256]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt one]

end Setting

end Omegyu.Compile.Sim
