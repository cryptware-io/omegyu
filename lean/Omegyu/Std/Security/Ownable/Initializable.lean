import Omegyu.Std.Security.Initializable

/-! # A two-step ownership component with an explicit initial admin -/

namespace Omegyu.Std

@[evm_simp] def Ownable.state : StoreOf Ownable.State := Store.root _

/-- Two-step ownership as a part: its constructor takes the first owner.
The owner's cell names the instance. -/
def Ownable.twoStep (o : StoreOf Ownable.State := Ownable.state) : Part [Address] Unit :=
  (Ownable.module o).behind (Ownable.init o) |>.once o.owner

end Omegyu.Std
