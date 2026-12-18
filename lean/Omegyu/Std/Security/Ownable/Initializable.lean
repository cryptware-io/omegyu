import Omegyu.Std.Security.Initializable

/-! # A two-step ownership component with an explicit initial admin -/

namespace Omegyu.Std

@[evm_simp] def Ownable.state : StoreOf Ownable.State := Store.root _

def Ownable.twoStep (o : StoreOf Ownable.State := Ownable.state) : Initializable.Part [Address] where
  cell := o.owner
  api := Ownable.module o
  setup := Ownable.init o

end Omegyu.Std
