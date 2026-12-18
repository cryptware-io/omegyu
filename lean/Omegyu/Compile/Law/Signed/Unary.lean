import Omegyu.Compile.Law.Signed.Checked
import Omegyu.Compile.Law.Signed.Leaves

/-!
# Negation and complement

A negation subtracts from zero and panics for the least value, the only
one whose negation is out of range.  A complement inverts every bit of the
leaves and masks an unsigned word to its width; the complement of a
sign-extended word is sign-extended.
-/

namespace Omegyu.Compile.Signed

open Wide (Reads Continues Lands Grows value)

/-- A value of no bits is zero. -/
theorem toInt_of_width_zero {w : Nat} (h : w = 0) (v : BitVec w) : v.toInt = 0 := by
  subst h
  have lt := v.isLt
  have zero : v.toNat = 0 := by simp at lt; omega
  rw [BitVec.toInt_eq_toNat_bmod, zero]
  rfl

/-- A checked negation: only the least value has no negation in range. -/
theorem neg_lands {n : Fin 257} (x : (Ty.int n).denote) {xe : Ir.Expr}
    {use : Ir.Expr → LowerM Ir.Code} {g g' : Lowering} {code : Ir.Code}
    (built : (neg n.val xe use).run g = .ok (code, g')) (rx : Reads g.nextVar xe)
    (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)
    (hx : [xe.eval c s.vars] = Ty.encode (.int n) x) :
    Lands use (fun r => [r]) g g' code c s m ((UnOp.neg (n := n)).eval x) := by
  show Lands _ _ _ _ _ _ _ _ ((Integer.int n).exact (-x.toInt))
  unfold neg at built
  by_cases zero : n.val = 0
  · rw [ite_eq_left zero] at built
    have x0 := toInt_of_width_zero zero x
    have h0 : (Integer.int n).holds (-x.toInt) = true := by
      have := holds_toInt (n := n) 0#n.val
      rwa [BitVec.toInt_zero, ← Int.neg_zero, ← x0] at this
    unfold Integer.exact
    rw [ite_eq_left h0]
    refine use_lands built (Reads.lit _ _) c s m ?_
    show [BitVec.ofNat 256 0] = [(BitVec.ofInt n.val (-x.toInt)).signExtend 256]
    rw [extend_ofInt h0, x0]
    rfl
  · rw [ite_eq_right zero] at built
    have pos : 0 < n.val := Nat.pos_of_ne_zero zero
    have named := Wide.named_continues built rx c s m
    have ax := toInt_extend x (width n)
    have bx := toInt_bounds x (k := n.val - 1) (by omega)
    have test : ∀ ρ a, a.eval c ρ = x.signExtend 256 →
        ((Ir.Expr.bin .eq a (least n.val)).eval c ρ = 0 ↔
          (Integer.int n).holds (-x.toInt) = true) := by
      intro ρ a ha
      show Ir.ofBool (a.eval c ρ == (least n.val).eval c ρ) = 0 ↔ _
      rw [Wide.ofBool_eq_zero, beq_eq_false_iff_ne, ne_eq, ← BitVec.toInt_inj, ha, ax,
        least_toInt pos (width n), Integer.holds_int n _ pos]
      omega
    unfold Integer.exact
    split
    · next holds =>
      refine Lands.of_ok rfl (Continues.chain named ?_)
      intro a g₁ k g₂ ρ _ hk _ ra _ ha
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
      have ha' : a.eval c ρ = x.signExtend 256 := ha.trans (word_of_encode hx)
      obtain ⟨k', g₃, hk', hk⟩ := Wide.bind_ok hk
      obtain ⟨rfl, rfl⟩ := Wide.pure_ok hk
      refine continues_congr ((run_check c _ m _ _ _).trans
        (ite_eq_left ((test ρ a ha').2 holds))) (Continues.here hk' ?_ ?_)
      · intro e he
        rw [List.mem_singleton] at he
        subst he
        exact Reads.bin.2 ⟨Reads.lit _ _, ra a (.head _)⟩
      · show [(0 : U256) - a.eval c ρ] = [(BitVec.ofInt n.val (-x.toInt)).signExtend 256]
        congr 1
        refine word_of_toInt ?_ holds
        have word := (holds_word (n := ⟨256, by decide⟩) rfl _).1 (holds_mono (width n) holds)
        rw [ha', BitVec.toInt_sub, zero_toInt, ax, Int.zero_sub]
        exact bmod_word word.1 word.2
    · next holds =>
      refine lands_panic (continues_panics named ?_)
      intro a g₁ k g₂ ρ _ hk _ _ ha
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
      have ha' : a.eval c ρ = x.signExtend 256 := ha.trans (word_of_encode hx)
      obtain ⟨k', g₃, hk', hk⟩ := Wide.bind_ok hk
      obtain ⟨rfl, rfl⟩ := Wide.pure_ok hk
      exact (run_check c _ m _ _ _).trans (ite_eq_right fun h => holds ((test ρ a ha').1 h))

/-- The complement of a number below `2 ^ n`, in a word of 256 bits, taken
modulo `2 ^ n`. -/
private theorem complement_mod {n a : Nat} (le : n ≤ 256) (lt : a < 2 ^ n) :
    (2 ^ 256 - 1 - a) % 2 ^ n = 2 ^ n - 1 - a := by
  have split : 2 ^ 256 = 2 ^ n * 2 ^ (256 - n) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' le]
  have pos : 0 < 2 ^ (256 - n) := Nat.two_pow_pos _
  rw [split]
  generalize 2 ^ (256 - n) = Q at *
  generalize 2 ^ n = P at *
  have big := Nat.le_mul_of_pos_right P pos
  have parts : P * Q - 1 - a = (P - 1 - a) + P * (Q - 1) := by
    rw [Nat.mul_sub_one]
    omega
  rw [parts, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- A complement: of every bit of the leaves, masked to the width of an
unsigned integer. -/
theorem complement_lands {a : Ty} (t : Integer a) (x : a.denote) {ws : List Ir.Expr}
    {use : Use} {g g' : Lowering} {code : Ir.Code}
    (built : (complement t ws use).run g = .ok (code, g'))
    (reads : ∀ e ∈ ws, Reads g.nextVar e) (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)
    (hx : ws.map (·.eval c s.vars) = Ty.encode a x) :
    Lands use id g g' code c s m ((UnOp.complement t).eval x) := by
  cases t with
  | uint n =>
    obtain ⟨w, rfl, hw⟩ := List.map_eq_singleton_iff.1 hx
    have rw' := reads w (.head _)
    refine Lands.of_ok rfl (Continues.here built ?_ ?_)
    · intro e he
      simp only [id, List.mem_singleton] at he
      subst he
      exact mask_reads (Reads.un.2 rw')
    · show [(mask n.val (.un .not w)).eval c s.vars] = [(~~~x).setWidth 256]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [mask_toNat]
      show (~~~(w.eval c s.vars)).toNat % 2 ^ n.val = ((~~~x).setWidth 256).toNat
      rw [hw, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not,
        Nat.mod_eq_of_lt (a := x.toNat) (by
          have : 2 ^ n.val ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (width n)
          have := x.isLt
          omega),
        complement_mod (width n) x.isLt, Nat.mod_eq_of_lt (by
          have : 2 ^ n.val ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (width n)
          omega)]
  | int n =>
    obtain ⟨w, rfl, hw⟩ := List.map_eq_singleton_iff.1 hx
    have rw' := reads w (.head _)
    refine Lands.of_ok rfl (Continues.here built ?_ ?_)
    · intro e he
      simp only [id, List.mem_singleton] at he
      subst he
      by_cases zero : n.val = 0
      · rw [ite_eq_left zero]
        exact Reads.lit _ _
      · rw [ite_eq_right zero]
        exact Reads.un.2 rw'
    · show [(if n.val = 0 then lit 0 else .un .not (low [w])).eval c s.vars] =
        [(~~~x).signExtend 256]
      congr 1
      by_cases zero : n.val = 0
      · rw [ite_eq_left zero]
        apply BitVec.toInt_inj.1
        rw [toInt_extend _ (width n), toInt_of_width_zero zero]
        rfl
      · rw [ite_eq_right zero, BitVec.signExtend_not (Nat.pos_of_ne_zero zero), ← hw]
        rfl
  | wide k =>
    refine Lands.of_ok rfl (Continues.here built ?_ ?_)
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact Reads.un.2 (reads e' he')
    · obtain ⟨length, number⟩ := (Wide.encode_wide x).1 hx
      have same : List.map (fun e : Ir.Expr => e.eval c s.vars) (ws.map (Ir.Expr.un .not)) =
          (ws.map (fun e : Ir.Expr => e.eval c s.vars)).map (~~~·) := by
        rw [List.map_map, List.map_map]
        rfl
      show List.map (fun e : Ir.Expr => e.eval c s.vars) (ws.map (Ir.Expr.un .not)) =
        Ty.encode (.wide k) (~~~x)
      rw [same]
      refine (Wide.encode_wide (~~~x)).2 ⟨?_, ?_⟩
      · rw [List.length_map, length]
      · rw [value_not, number, length, BitVec.toNat_not]

end Omegyu.Compile.Signed
