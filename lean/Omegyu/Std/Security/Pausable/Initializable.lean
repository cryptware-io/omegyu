import Omegyu.Std.Security.Initializable
import Omegyu.Std.Security.Pausable

/-! # A pause switch with component-owned storage -/

namespace Omegyu.Std.Pausable

@[evm_simp] def flag := Root.named Bool "Omegyu.Std.Pausable.paused"
@[evm_simp] def state : StoreOf Bool := flag.ref

/-- Check the initial state before granting control. A fresh switch is
already unpaused and requires no persistent write. -/
def controlled {ts} (authorize : Action [] Unit) (p : StoreOf Bool := state) :
    Initializable.Part ts where
  cell := p
  api := module p authorize
  setup := Handler.ofArgs fun _ => whenNotPaused p

end Omegyu.Std.Pausable
