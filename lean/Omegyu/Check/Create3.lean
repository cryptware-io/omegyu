import Omegyu.Check
import Omegyu.Logic.Create3World
import Omegyu.Logic.Relay

/-! # Register the fixed CREATE3 relay in a three-way scenario -/

namespace Omegyu.Check.Net

def prepareCreate3 (net : Net) : Except String Net :=
  let n := Ir.Expr.env .calldatasize
  let zero := Ir.Expr.lit 0
  let code := Ir.Code.calldatacopy zero zero n (.create 0 (.env .callvalue) zero n none .stop)
  net.prepareImage ⟨Create3.relay.toArray⟩ Create3.image
    Create3.runtime
    (fun a => ⟨a, [], code, 0, ⟨0, 0⟩⟩)

end Omegyu.Check.Net
