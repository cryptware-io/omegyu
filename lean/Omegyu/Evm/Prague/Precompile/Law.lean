import Omegyu.Evm.Prague.Precompile
import Omegyu.Evm.Gas.Precompile.Law

/-! # Prague native tariffs and return size bounds -/

namespace Omegyu.Evm.Prague.Precompile

open Gas Gas.Precompile

/-- Even when the public key cannot be recovered, a bad v succeeds
and returns no bytes. Right padding applies to short inputs. -/
theorem bad_v (input : ByteArray) (h : read input 32 32 ≠ 27) (h' : read input 32 32 ≠ 28) :
    table.quote 1 input = some (.charge 3000 (.known .empty)) := by
  change some (ecRecover input) = _
  simp [ecRecover, h, h']

theorem words_price (input : ByteArray) :
    table.quote 2 input = some (.charge (60 + 12 * ((input.size + 31) / 32)) (.total 32)) ∧
    table.quote 3 input = some (.charge (600 + 120 * ((input.size + 31) / 32)) (.total 32)) ∧
    table.quote 4 input = some (.charge (15 + 3 * ((input.size + 31) / 32)) (.known input)) :=
  ⟨rfl, rfl, rfl⟩

theorem curves (input : ByteArray) :
    table.quote 6 input = some (.charge 150 (.checked 64)) ∧
    table.quote 7 input = some (.charge 6000 (.checked 64)) := ⟨rfl, rfl⟩

theorem pairs (input : ByteArray) (n : Nat) (h : input.size = 192 * (n + 1)) :
    table.quote 8 input = some (.charge (45000 + 34000 * (n + 1)) (.checked 32)) := by
  change some (pairing input) = _
  simp [pairing, bn254PairingCost, h]

theorem rounds (input : ByteArray) (h : input.size = 213) (flag : read input 212 1 ≤ 1) :
    table.quote 9 input = some (.charge (read input 0 4) (.total 64)) := by
  change some (blake2f input) = _
  simp [blake2f, h, flag]

theorem kzg (input : ByteArray) (h : input.size = 192) :
    table.quote 10 input = some (.charge 50000 (.checked 64)) := by
  change some (pointEvaluation input) = _
  simp [pointEvaluation, pointEvaluationCost, h]

theorem bad_lengths (input : ByteArray) :
    (table.quote 8 input = some .malformed ↔ input.size % 192 ≠ 0) ∧
    (table.quote 9 input = some .malformed ↔ input.size ≠ 213 ∨ read input 212 1 > 1) ∧
    (table.quote 10 input = some .malformed ↔ input.size ≠ 192) := by
  change (some (pairing input) = _ ↔ _) ∧ (some (blake2f input) = _ ↔ _) ∧
    (some (pointEvaluation input) = _ ↔ _)
  unfold pairing blake2f pointEvaluation
  grind

/-- The EIP-2565 complexity and iteration factors, with the one-iteration
minimum even on a zero exponent. -/
theorem exponent_price (b e m head : Nat) :
    modExpCost b e m head =
      max 200 (((max b m + 7) / 8) ^ 2 * max 1 (head.log2 + (e - 32) * 8) / 3) := by
  simp only [modExpCost, Nat.pow_two, Nat.mul_comm (e - 32), Nat.add_comm head.log2]

/-- Identity determines the largest possible reply above a small fixed
allowance. In particular, a MODEXP declaration cannot force a larger allocation. -/
def limit (grant : Nat) : Nat := max 64 (32 * ((grant - 15) / 3))

theorem modulus_fits {b e m head k : Nat} (h : modExpCost b e m head ≤ k) : m ≤ limit k := by
  unfold modExpCost at h
  unfold limit
  let w := (max b m + 7) / 8
  let i := max 1 (8 * (e - 32) + head.log2)
  change max 200 (w * w * i / 3) ≤ k at h
  by_cases small : w < 3
  · omega
  have enough : 3 * w ≤ w * w * i :=
    Nat.le_trans (Nat.mul_le_mul_right w (Nat.le_of_not_gt small))
      (Nat.le_mul_of_pos_right _ (by unfold i; omega))
  omega

theorem discount_floor (g : Crypto.Group) (n : Nat) : 500 ≤ discount g n := by
  unfold discount
  cases h : (discounts g)[min (n - 1) 127]? with
  | none => exact by decide
  | some d =>
    have all : ∀ x ∈ discounts g, 500 ≤ x := by cases g <;> decide +kernel
    exact all _ (List.mem_of_getElem? h)

theorem msm_floor (g : Crypto.Group) {n : Nat} (pos : 1 ≤ n) : 6000 ≤ msmCost g n := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul pos
    (show 12000 ≤ (match g with | .g1 => 12000 | .g2 => 22500) by cases g <;> decide))
    (discount_floor g n)
  unfold msmCost
  exact Nat.div_le_div_right (c := 1000) h

private theorem fits (a : Address) (input : ByteArray) (fee : Nat) (rule : Rule) (k : Nat)
    (h : table.quote a input = some (.charge fee rule)) (le : fee ≤ k) :
    rule.limit ≤ limit k := by
  simp only [Table.quote, Option.map_eq_some_iff, List.lookup_eq_some_iff] at h
  obtain ⟨tariff, ⟨l, r, eq, _⟩, result⟩ := h
  have mem : (a, tariff) ∈ table.entries := by rw [eq]; simp
  simp only [table, entries, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h.2] at result <;> clear h
  · dsimp only [ecRecover] at result
    split at result <;> cases result <;> simp [Rule.limit, limit] <;> omega
  · cases result; simp [Rule.limit, limit]; omega
  · cases result; simp [Rule.limit, limit]; omega
  · cases result; unfold words at le; simp only [Rule.limit, limit]; omega
  · unfold modExp at result
    dsimp only at result
    split at result
    · cases result; simp [Rule.limit]
    · cases result; exact modulus_fits le
  · cases result; exact Nat.le_max_left _ _
  · cases result; exact Nat.le_max_left _ _
  · unfold pairing at result
    split at result
    · split at result
      · cases result
        have size : (U256.toBytes 1).size = 32 := by decide +kernel
        simp only [Rule.limit, size, limit]; omega
      · cases result; simp [Rule.limit, limit]; omega
    · contradiction
  · unfold blake2f at result
    split at result <;> cases result
    exact Nat.le_max_left _ _
  · unfold pointEvaluation at result
    split at result <;> cases result
    exact Nat.le_max_left _ _

  all_goals first | unfold fixed at result | unfold batch at result
  all_goals split at result <;> cases result
  all_goals simp only [Rule.limit, limit]
  all_goals try simp only [g1AddCost, g2AddCost, mapFpCost, mapFp2Cost] at le
  all_goals first
    | omega
    | have := msm_floor .g1 (n := input.size / 160) (by omega); omega
    | have := msm_floor .g2 (n := input.size / 288) (by omega); omega

theorem reply_bound (host : Host := fun _ _ => none) :
    Fork.ReplyBound (table.oracle host) limit := Table.output fits host

end Omegyu.Evm.Prague.Precompile
