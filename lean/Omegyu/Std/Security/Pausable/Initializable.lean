import Omegyu.Std.Security.Initializable
import Omegyu.Std.Security.Pausable

/-! # A pause switch with component-owned storage -/

namespace Omegyu.Std.Pausable

@[evm_simp] def flag := Root.named Bool "Omegyu.Std.Pausable.paused"
@[evm_simp] def state : StoreOf Bool := flag.ref

/-- Check the initial state before granting control. A fresh switch is
already unpaused and requires no persistent write. The part takes no
argument, and the switch names the instance. -/
def controlled (authorize : Action [] Unit) (p : StoreOf Bool := state) : Part [] Unit :=
  (module p authorize).behind (whenNotPaused p) |>.once p

end Omegyu.Std.Pausable
