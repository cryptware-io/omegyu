import Omegyu.Lang.Contract
import Omegyu.Evm.Fork.Calls

/-!
# Gas requested on outgoing calls

The inventory describes syntactic sites. A loop can visit a site many
times. The grant law applies to each visit with the indicated operand,
for any available gas and any behavior of the recipient.
-/

namespace Omegyu

/-- The five source forms that lower to an opcode with a gas operand. -/
def Stmt.callGas {ι : Operand} : {τ : Ty} → Stmt Blank ι τ → List CallGas
  | _, .call _ _ _ _ gas | _, .transfer _ _ gas _ | _, .rawCall _ gas
  | _, .staticCall _ gas | _, .delegateCall _ gas => [gas]
  | _, _ => []

def Method.callGas {ι : Operand} (m : Method ι) : List CallGas :=
  Stmt.gather Stmt.callGas (Fn.blank m.body)

namespace CallGas

open Evm

/-- The actual budget includes any stipend, even when the EIP-150
limit clips the requested gas. -/
theorem grant_le {fork : Fork} {f : Frame} {n : Nat} {pays : Bool}
    (operand : fork.spec.action f = .call n pays) (available : Nat) :
    fork.grant f available ≤ n + if pays then 2300 else 0 := by
  simp only [Fork.grant, operand]
  exact Nat.add_le_add_right (Nat.min_le_right _ _) _

/-- With enough gas after overhead the requested operand is honored. -/
theorem grant_eq {fork : Fork} {f : Frame} {n available : Nat} {pays : Bool}
    (operand : fork.spec.action f = .call n pays)
    (enough : n ≤ available - available / 64) :
    fork.grant f available = n + if pays then 2300 else 0 := by
  simp only [Fork.grant, operand, Nat.min_eq_right enough]

/-- A stipend-inclusive limit holds for both zero and nonzero payments. -/
theorem withStipend_le {fork : Fork} {f : Frame} {limit n : Nat} {pays : Bool}
    {enough : 2300 ≤ limit} {fits : limit - 2300 < 2^256} {word : n < 2^256}
    (choice : withStipend limit enough fits = request n word)
    (operand : fork.spec.action f = .call n pays) (available : Nat) :
    fork.grant f available ≤ limit := by
  have eq : limit - 2300 = n := request.inj choice
  have := grant_le operand available
  split at this <;> omega

end CallGas

end Omegyu
