import Omegyu.Compile.Law.Lower.Concat
import Omegyu.Compile.Law.Lower.CopiedValues

/-! Copying a whole EVM buffer into a new DSL byte string from dirty memory. -/

namespace Omegyu.Compile.Sim.Setting

theorem fill_buffer (input : Bool) {m : Ir.Machine} {c : Ir.Context} {s : Ir.Scope} {k : Ir.Code}
    {p size : Ir.Expr} {v : List UInt8}
    (safe : ∀ cl, c.cells = some cl → cl.hi ≤ m.heap)
    (ptr : p.eval c s.vars = BitVec.ofNat 256 m.heap)
    (len : size.eval c s.vars = BitVec.ofNat 256 v.length)
    (small : v.length < 2 ^ 64) (low : m.heap < 2 ^ 64)
    (out : (if input then c.calldata else m.returned) = ⟨v.toArray⟩) :
    let start := plus p 32
    let top := m.heap + (32 * Codec.chunks v.length + 32)
    (Ir.Code.mstore p size (.mstore (.bin .add start size) (lit 0)
      ((if input then Ir.Code.calldatacopy else Ir.Code.returndatacopy) start (lit 0) size k))).run c s {m with heap := top} =
        k.run c s (filledText m v) := by
  have addr : (p.eval c s.vars).toNat = m.heap := by rw [ptr, Codec.toNat_lit (by omega)]
  have data : ((plus p 32).eval c s.vars).toNat = m.heap + 32 := by
    rw [Codec.eval_plus, BitVec.toNat_add, addr, Codec.toNat_lit (by decide),
      Nat.mod_eq_of_lt (by omega)]
  have last : ((Ir.Expr.bin .add (plus p 32) size).eval c s.vars).toNat =
      m.heap + 32 + v.length := by
    change ((plus p 32).eval c s.vars + size.eval c s.vars).toNat = _
    rw [BitVec.toNat_add, data, len, Codec.toNat_lit (by omega), Nat.mod_eq_of_lt (by omega)]
  have clear := fun cl h => Nat.le_trans (safe cl h) (Nat.le_add_right _ 32)
  have clear' := fun cl h => Nat.le_trans (clear cl h) (Nat.le_add_right _ v.length)
  have padded : Ir.padded ⟨v.toArray⟩ 0 v.length = ⟨v.toArray⟩ := by
    rw [padded_prefix _ _ _ (by simp [ByteArray.size])]
    apply ByteArray.ext
    simp
  have zero : ((lit 0).eval c s.vars).toNat = 0 := rfl
  cases input <;> simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢ <;>
    simp only [Ir.Code.run, addr, last, data, hit_above safe, hit_above clear,
    hit_above clear', len, out, zero, Bool.false_eq_true, ↓reduceIte,
    Codec.toNat_lit (show v.length < 2 ^ 256 by omega), Nat.zero_add,
    ByteArray.size, List.size_toArray, gt_iff_lt, Nat.lt_irrefl, padded]
  all_goals unfold filledText
  all_goals try simp only [out]
  all_goals rfl

end Omegyu.Compile.Sim.Setting
