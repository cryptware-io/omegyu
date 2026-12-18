import Omegyu.Compile.Law.Wide.Limbs
import Omegyu.Compile.Lower.Signed
import Omegyu.Logic.Signed

/-!
# Signed integers in a word

A signed integer of `n` bits is kept as its value sign-extended to the word
(`BitVec.signExtend 256`), which has the same integer (`toInt_extend`).  A
word sign-extended from its low `n` bits (`signExtended`) has its integer
reduced into the range of `n` bits (`toInt_extended`), so the word is its
own sign extension exactly when the range holds its integer
(`outside_eval`).  `ranged` names a result exact in the word and gives it on
when it is in range, which is `Integer.exact` of its integer
(`ranged_lands`): the checked operations below 256 bits are that.
-/

namespace Omegyu.Compile.Signed

open Wide (Reads Continues Lands Grows)

/-- The bits of a signed type fit a word. -/
theorem width (n : Fin 257) : n.val ≤ 256 := Nat.le_of_lt_succ n.isLt

private theorem extend_width (W : U256) {k n : Nat} (h : k = n) :
    (W.setWidth k).signExtend 256 = (W.setWidth n).signExtend 256 := by
  subst h; rfl

/-- `signExtended n e` is the word of `e` sign-extended from its low `n`
bits, for every `n`: zero at none and the word itself from 256 on. -/
theorem signExtended_eval (n : Nat) (e : Ir.Expr) (c : Ir.Context) (ρ : Ir.Vars) :
    (signExtended n e).eval c ρ = ((e.eval c ρ).setWidth n).signExtend 256 := by
  unfold signExtended
  split
  · next zero =>
    subst zero
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Wide.lit_eval, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last]
  · split
    · next _ big =>
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, hi, decide_true,
        Bool.true_and, Nat.lt_of_lt_of_le hi big, ite_true]
    · split
      · next zero big bytes =>
        simp only [Ir.Expr.eval, Ir.Op2.eval, Ir.signExtend]
        have small : ((lit (n / 8 - 1)).eval c ρ).toNat = n / 8 - 1 := by
          rw [Wide.lit_eval, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        simp only [small]
        rw [ite_eq_right (by omega)]
        exact extend_width _ (by omega)
      · next zero big bytes =>
        simp only [Ir.Expr.eval, Ir.Op2.eval, Wide.lit_eval, BitVec.toNat_ofNat]
        have small : (256 - n) % 2 ^ 256 = 256 - n := Nat.mod_eq_of_lt (by omega)
        rw [small]
        split
        · apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last, hi,
            decide_true, Bool.true_and]
          by_cases low : i < n
          · simp only [low, ite_true, show 256 - n + i < 256 by omega, decide_true,
              Bool.true_and, show ¬(256 ≤ i) by omega, decide_false, Bool.not_false,
              show ¬(256 - n + i < 256 - n) by omega]
            congr 1
            omega
          · simp only [low, ite_false, show ¬(256 - n + i < 256) by omega,
              show ¬(256 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and,
              show 256 - 1 < 256 by omega, show ¬(256 - 1 < 256 - n) by omega, decide_true,
              show n - 1 < n by omega]
            congr 1
            omega
        · next h => omega

/-- The word of a signed integer of at most 256 bits has its integer. -/
theorem toInt_extend {n : Nat} (x : BitVec n) (h : n ≤ 256) :
    (x.signExtend 256).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le h

/-- A word sign-extended from its low `n` bits has its integer reduced into
the range of `n` bits. -/
theorem toInt_extended {n : Nat} (W : U256) (h : n ≤ 256) :
    ((W.setWidth n).signExtend 256).toInt = W.toInt.bmod (2 ^ n) := by
  rw [BitVec.toInt_signExtend_of_le h, BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod W,
    Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 h)]

/-- A signed type holds an integer exactly when reducing it into the range
leaves it. -/
theorem holds_iff (n : Fin 257) (i : Int) :
    (Integer.int n).holds i = true ↔ i.bmod (2 ^ n.val) = i := by
  have pos : 0 < 2 ^ n.val := Nat.two_pow_pos _
  have p : ((2 ^ n.val : Nat) : Int) = 2 ^ n.val := by simp
  simp only [Integer.holds, decide_eq_true_eq]
  constructor
  · intro h
    apply Int.bmod_eq_of_le <;> rw [p] <;> omega
  · intro h
    have lo := Int.le_bmod (x := i) pos
    have hi := Int.bmod_lt (x := i) pos
    rw [h, p] at lo hi
    omega

/-- A narrower signed type holds what a wider one does not exceed. -/
theorem holds_mono {n m : Fin 257} (le : n.val ≤ m.val) {i : Int}
    (h : (Integer.int n).holds i = true) : (Integer.int m).holds i = true := by
  have mono : ((2 ^ n.val : Nat) : Int) ≤ ((2 ^ m.val : Nat) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) le
  simp only [Integer.holds, decide_eq_true_eq, Int.natCast_pow, Int.cast_ofNat_Int] at h mono ⊢
  omega

/-- The integer of a signed value is in the range of its width, and so in
any wider one. -/
theorem toInt_bounds {n : Nat} (x : BitVec n) {k : Nat} (h : n ≤ k + 1) :
    -2 ^ k ≤ x.toInt ∧ x.toInt < 2 ^ k := by
  have lo := BitVec.le_toInt x
  have hi := BitVec.toInt_lt (x := x)
  have mono : ((2 ^ (n - 1) : Nat) : Int) ≤ ((2 ^ k : Nat) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Int.natCast_pow, Int.cast_ofNat_Int] at mono
  omega

/-- A signed value's type holds its integer. -/
theorem holds_toInt {n : Fin 257} (x : BitVec n.val) : (Integer.int n).holds x.toInt = true :=
  Integer.holds_toInt (.int n) x

/-- The word of an integer a signed type holds is its value in the type,
sign-extended. -/
theorem extend_ofInt {n : Fin 257} {i : Int} (h : (Integer.int n).holds i = true) :
    (BitVec.ofInt n.val i).signExtend 256 = BitVec.ofInt 256 i := by
  have wide := (holds_iff ⟨256, by decide⟩ i).1 (holds_mono (Nat.le_of_lt_succ n.isLt) h)
  apply BitVec.toInt_inj.1
  rw [toInt_extend _ (Nat.le_of_lt_succ n.isLt), BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    (holds_iff n i).1 h]
  exact wide.symm

/-- A word whose integer a signed type holds is the word of its value. -/
theorem word_of_toInt {n : Fin 257} {W : U256} {i : Int} (hi : W.toInt = i)
    (h : (Integer.int n).holds i = true) : W = (BitVec.ofInt n.val i).signExtend 256 := by
  rw [extend_ofInt h, ← hi, BitVec.ofInt_toInt]

/-- Two words are equal when their integers are. -/
theorem eq_of_toInt {W V : U256} (h : W.toInt = V.toInt) : W = V := BitVec.toInt_inj.1 h

theorem zero_toInt : (0 : U256).toInt = 0 := BitVec.toInt_zero

theorem slt_toInt (a b : U256) : a.slt b = decide (a.toInt < b.toInt) := rfl

/-- The word of a signed value is zero exactly when the value is. -/
theorem extend_eq_zero {n : Nat} (y : BitVec n) (h : n ≤ 256) : y.signExtend 256 = 0 ↔ y = 0 := by
  rw [← BitVec.toInt_inj, toInt_extend y h, zero_toInt, ← BitVec.toInt_inj,
    show (0 : BitVec n).toInt = 0 from BitVec.toInt_zero]

/-- A word is zero exactly when its integer is. -/
theorem word_eq_zero (W : U256) : W = 0 ↔ W.toInt = 0 := by
  rw [← BitVec.toInt_inj, zero_toInt]

private theorem xor_eq_zero (x y : U256) : x ^^^ y = 0 ↔ x = y := BitVec.xor_eq_zero_iff

/-- The word of a signed value is its only leaf. -/
theorem word_of_encode {n : Fin 257} {x : (Ty.int n).denote} {W : U256}
    (h : [W] = Ty.encode (.int n) x) : W = x.signExtend 256 :=
  (List.cons.inj h).1

/-- A word differs from its sign extension from the low `n` bits exactly
when the type of `n` bits does not hold its integer, for `n` below 256. -/
theorem outside_word {n : Nat} (h : n < 256) (W : U256) :
    W ^^^ (W.setWidth n).signExtend 256 = 0 ↔
      (Integer.int ⟨n, by omega⟩).holds W.toInt = true := by
  rw [xor_eq_zero, ← BitVec.toInt_inj, toInt_extended _ (by omega), holds_iff, eq_comm]

theorem outside_value (n : Nat) (w : Ir.Expr) (c : Ir.Context) (ρ : Ir.Vars) :
    (outside n w).eval c ρ = w.eval c ρ ^^^ ((w.eval c ρ).setWidth n).signExtend 256 := by
  show (w.eval c ρ) ^^^ (signExtended n w).eval c ρ = _
  rw [signExtended_eval]

/-- `outside n w` is zero exactly when the type of `n` bits holds the
integer of the word, for `n` below 256. -/
theorem outside_eval {n : Nat} (h : n < 256) (w : Ir.Expr) (c : Ir.Context) (ρ : Ir.Vars) :
    (outside n w).eval c ρ = 0 ↔
      (Integer.int ⟨n, by omega⟩).holds (w.eval c ρ).toInt = true := by
  rw [outside_value, outside_word h]

/-- `outside n w` is zero exactly when the word is the sign extension of its
low `n` bits, for every `n`. -/
theorem outside_zero (n : Nat) (w : Ir.Expr) (c : Ir.Context) (ρ : Ir.Vars) :
    (outside n w).eval c ρ = 0 ↔ w.eval c ρ = ((w.eval c ρ).setWidth n).signExtend 256 := by
  rw [outside_value, xor_eq_zero]

theorem ofBool_or_eq_zero (a b : Bool) :
    Ir.ofBool a ||| Ir.ofBool b = 0 ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> decide

theorem ofBool_and_eq_zero (a b : Bool) :
    Ir.ofBool a &&& Ir.ofBool b = 0 ↔ ¬(a = true ∧ b = true) := by
  cases a <;> cases b <;> decide

theorem ofBool_xor_eq_zero (a b : Bool) : Ir.ofBool a ^^^ Ir.ofBool b = 0 ↔ a = b := by
  cases a <;> cases b <;> decide

theorem ofBool_ne_zero (a : Bool) : Ir.ofBool a ≠ 0 ↔ a = true := by
  cases a <;> decide

theorem outside_reads {n m : Nat} {w : Ir.Expr} (h : Reads m w) : Reads m (outside n w) := by
  refine Reads.bin.2 ⟨h, ?_⟩
  unfold signExtended
  split
  · exact Reads.lit _ _
  · split
    · exact h
    · split
      · exact Reads.bin.2 ⟨Reads.lit _ _, h⟩
      · exact Reads.bin.2 ⟨Reads.lit _ _, Reads.bin.2 ⟨Reads.lit _ _, h⟩⟩

theorem signExtended_reads {n m : Nat} {w : Ir.Expr} (h : Reads m w) :
    Reads m (signExtended n w) :=
  (Reads.bin.1 (outside_reads (n := n) h)).2

/-- The least signed integer of `n` bits in a word. -/
theorem least_word {n : Nat} (pos : 0 < n) (le : n ≤ 256) :
    (BitVec.ofInt 256 (-2 ^ (n - 1))).toInt = -2 ^ (n - 1) := by
  have mono : ((2 ^ (n - 1) : Nat) : Int) ≤ ((2 ^ 255 : Nat) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Int.natCast_pow, Int.cast_ofNat_Int] at mono
  have pos' : (0 : Int) < 2 ^ (n - 1) := by
    have : 0 < 2 ^ (n - 1) := Nat.two_pow_pos _
    exact_mod_cast this
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> simp only [Int.natCast_pow, Int.cast_ofNat_Int] <;> omega

/-- The word of the least signed integer of `n` bits. -/
theorem least_toInt {n : Nat} (pos : 0 < n) (le : n ≤ 256) (c : Ir.Context) (ρ : Ir.Vars) :
    ((least n).eval c ρ).toInt = -2 ^ (n - 1) :=
  least_word pos le

/-- The word of the greatest signed integer of `n` bits, and zero at none. -/
theorem greatest_toNat (n : Nat) (le : n ≤ 256) (c : Ir.Context) (ρ : Ir.Vars) :
    ((greatest n).eval c ρ).toNat = 2 ^ (n - 1) - 1 ∨ (n = 0 ∧ ((greatest n).eval c ρ) = 0) := by
  unfold greatest
  split
  · exact .inr ⟨by assumption, rfl⟩
  · left
    rw [Wide.lit_eval, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have : 2 ^ (n - 1) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ 255 < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by decide)
    omega

theorem not_zero_toInt : (~~~(0 : U256)).toInt = -1 := by
  rw [show (~~~(0 : U256)) = BitVec.allOnes 256 from BitVec.not_zero, BitVec.toInt_allOnes]
  rfl

/-- The word of all ones is -1. -/
theorem ones_toInt (c : Ir.Context) (ρ : Ir.Vars) : (ones.eval c ρ).toInt = -1 :=
  not_zero_toInt

/-- `above w bound` is not zero exactly when the word is above the bound,
unsigned. -/
theorem above_eval (w bound : Ir.Expr) (c : Ir.Context) (ρ : Ir.Vars) :
    (above w bound).eval c ρ = 0 ↔ (w.eval c ρ).toNat ≤ (bound.eval c ρ).toNat := by
  show Ir.ofBool _ = 0 ↔ _
  rw [Wide.ofBool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def]
  omega

/-! ## Results in range -/

/-- Code that is equal in meaning to code that continues continues alike. -/
theorem continues_congr {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {code code' : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {P : List U256 → Prop} (same : code.run c s m = code'.run c s m)
    (h : Continues use leaves g g' code' c s m P) : Continues use leaves g g' code c s m P :=
  Continues.under (Wide.Grows.refl g) (Wide.Grows.refl g') (fun _ _ => rfl) same h

/-- Code that continues into code that panics panics. -/
theorem continues_panics {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {P : List U256 → Prop} {p : Nat} (h : Continues use leaves g g' code c s m P)
    (next : ∀ a g₁ k g₂ ρ, Grows g g₁ → (use a).run g₁ = .ok (k, g₂) →
      (∀ e ∈ leaves a, Reads g₁.nextVar e) → (∀ v, v < g.nextVar → ρ v = s.vars v) →
      P ((leaves a).map (·.eval c ρ)) →
      k.run c { s with vars := ρ } m = .reverted (Ir.panicData p)) :
    code.run c s m = .reverted (Ir.panicData p) := by
  obtain ⟨a, g₁, k, g₂, ρ, h₁, h₂, _, h₄, h₅, h₆, h₇⟩ := h
  exact h₇.trans (next a g₁ k g₂ ρ h₁ h₂ h₄ h₅ h₆)

/-- Code that gives one word to what uses it lands as a value of that
word. -/
theorem use_lands {τ : Ty} {r : τ.denote} {e : Ir.Expr} {use : Ir.Expr → LowerM Ir.Code}
    {g g' : Lowering} {code : Ir.Code} (built : (use e).run g = .ok (code, g'))
    (reads : Reads g.nextVar e) (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)
    (value : [e.eval c s.vars] = τ.encode r) :
    Lands use (fun r => [r]) g g' code c s m (pure r : Except Failure τ.denote) :=
  Lands.of_ok rfl (Continues.here built (fun e' he' => by
    rw [List.mem_singleton] at he'
    subst he'
    exact reads) value)

/-- A panic lands where the code panics alike. -/
theorem lands_panic {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {τ : Ty} {p : Nat} (h : code.run c s m = .reverted (Ir.panicData p)) :
    Lands use leaves g g' code c s m (throw (.panic p) : Except Failure τ.denote) := h

/-- Code that continues into code that does what an operation means does
it. -/
theorem Continues.lands {α β : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {use' : β → LowerM Ir.Code} {leaves' : β → List Ir.Expr} {g g' : Lowering}
    {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine} {P : List U256 → Prop}
    {τ : Ty} {r : Except Failure τ.denote}
    (h : Continues use leaves g g' code c s m P)
    (next : ∀ a g₁ k g₂ ρ, Grows g g₁ → (use a).run g₁ = .ok (k, g₂) → Grows g₂ g' →
      (∀ e ∈ leaves a, Reads g₁.nextVar e) → (∀ v, v < g.nextVar → ρ v = s.vars v) →
      P ((leaves a).map (·.eval c ρ)) → Lands use' leaves' g₁ g₂ k c { s with vars := ρ } m r) :
    Lands use' leaves' g g' code c s m r := by
  match r, next with
  | .ok r, next =>
    exact Continues.chain (use' := use') (leaves' := leaves') (Q := (· = τ.encode r)) h next
  | .error (.panic p), next =>
    exact Continues.ends (use' := use') (leaves' := leaves') (out := some p) (Q := fun _ => True)
      h next
  | .error (.error _ _), next =>
    obtain ⟨a, g₁, k, g₂, ρ, h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := h
    exact next a g₁ k g₂ ρ h₁ h₂ h₃ h₄ h₅ h₆
  | .error .refused, next =>
    obtain ⟨a, g₁, k, g₂, ρ, h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := h
    exact next a g₁ k g₂ ρ h₁ h₂ h₃ h₄ h₅ h₆

/-- Code that runs alike does alike. -/
theorem lands_congr {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {code code' : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {τ : Ty} {r : Except Failure τ.denote} (same : code.run c s m = code'.run c s m)
    (h : Lands use leaves g g' code' c s m r) : Lands use leaves g g' code c s m r := by
  match r, h with
  | .ok r, h => exact continues_congr (P := (· = τ.encode r)) same h
  | .error (.panic _), h => exact same.trans h
  | .error (.error _ _), h => exact h.elim
  | .error .refused, h => exact h.elim

/-- A checked branch: the code panics where the word is not zero, and runs
the code after it where it is. -/
theorem run_check (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine) (bad : Ir.Expr) (p : Nat)
    (k : Ir.Code) :
    (Ir.Code.branch bad (.panic p) k).run c s m =
      if bad.eval c s.vars = 0 then k.run c s m else .reverted (Ir.panicData p) := by
  show (if bad.eval c s.vars ≠ 0 then _ else _) = _
  by_cases h : bad.eval c s.vars = 0 <;> simp [h, Ir.Code.run]

/-- `ranged` gives on a result exact in the word when the type of `n` bits
holds its integer and panics otherwise: the meaning's `Integer.exact`. -/
theorem ranged_lands {n : Fin 257} (hn : n.val < 256) {r : Ir.Expr}
    {use : Ir.Expr → LowerM Ir.Code} {g g' : Lowering} {code : Ir.Code}
    (built : (ranged n.val r use).run g = .ok (code, g')) (reads : Reads g.nextVar r)
    (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine) :
    Lands use (fun r => [r]) g g' code c s m ((Integer.int n).exact (r.eval c s.vars).toInt) := by
  unfold ranged at built
  have named := Wide.named_continues built reads c s m
  unfold Integer.exact
  split
  · next holds =>
    refine Lands.of_ok rfl (Continues.chain named ?_)
    intro a g₁ k g₂ ρ _ hk _ ra _ ha
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
    obtain ⟨k', g₃, hk', hk⟩ := Wide.bind_ok hk
    obtain ⟨rfl, rfl⟩ := Wide.pure_ok hk
    refine continues_congr ?_ (Continues.here hk' (ra) ?_)
    · rw [run_check, ite_eq_left ((outside_eval hn a c ρ).2 (ha ▸ holds))]
    · show [a.eval c ρ] = [(BitVec.ofInt n.val _).signExtend 256]
      rw [extend_ofInt holds, ha, BitVec.ofInt_toInt]
  · next holds =>
    refine lands_panic (continues_panics named ?_)
    intro a g₁ k g₂ ρ _ hk _ _ ha
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
    obtain ⟨k', g₃, hk', hk⟩ := Wide.bind_ok hk
    obtain ⟨rfl, rfl⟩ := Wide.pure_ok hk
    rw [run_check, ite_eq_right]
    rw [outside_eval hn a c ρ, ha]
    simpa using holds

end Omegyu.Compile.Signed
