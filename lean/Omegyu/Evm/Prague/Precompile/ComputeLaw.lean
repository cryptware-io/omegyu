import Omegyu.Evm.Prague.Precompile.Compute
import Omegyu.Evm.Prague.Precompile.Law

/-!
# Observable properties independent of the curve implementation

These laws assume no cryptographic correctness. Membership is relative
to the supplied predicate. The membership check cannot be bypassed by
choosing an encoding of a different width.
-/

namespace Omegyu.Crypto.Curves

theorem accepts_iff (ops : Curves) (c : Curve) (g : Group) (data : ByteArray) :
    (∃ p, ops.point c g data = .ok p) ↔
      data.size = c.width g ∧ ops.member c g data = some true := by
  unfold point
  split
  · split <;> simp_all
  · simp_all

theorem empty_pairing (ops : Curves) (c : Curve) :
    pairing (ops := ops) (c := c) #[] = .ok true := rfl

end Omegyu.Crypto.Curves

namespace Omegyu.Evm.Prague.Precompile

open Gas Gas.Precompile Crypto

/-- An addition input needs only curve membership. Setting `subgroup`
also requires the subgroup test used in MSM and pairing. -/
theorem Bls.accepts_iff (ops : Bls) (g : Group) (subgroup : Bool) (raw : ByteArray) :
    (∃ p, Bls.point ops g subgroup raw = .ok p) ↔
      raw.size = Bls.width g / 64 * 48 ∧ ops.member g subgroup raw = some true := by
  unfold Bls.point
  split
  · split <;> simp_all
  · simp_all

/-- An underfunded request is independent of every foreign answer,
including an unavailable primitive. -/
theorem insufficient {g fee : Nat} {r : Request g} {a : Address} {rule : Rule}
    (ops : Curves) (target : r.msg.codeAddress = some a)
    (price : table.quote a r.msg.data = some (.charge fee rule)) (lt : g < fee) :
    oracle ops r = some ⟨0, .failed .outOfGas, Nat.zero_le g⟩ := by
  simp only [oracle, Table.oracle, target, bind, Option.bind, price]
  exact short lt

/-- No modular reduction of the two input field elements is permitted. -/
theorem Kzg.noncanonical (ops : Curves) (c p : ByteArray) (z y : U256)
    (bad : z ≥ Kzg.modulus ∨ y ≥ Kzg.modulus) :
    Kzg.verify ops c p z y = .error .invalid := by
  rcases bad with hz | hy
  · simp [Kzg.verify, hz] <;> rfl
  · simp [Kzg.verify, hy] <;> rfl

end Omegyu.Evm.Prague.Precompile
