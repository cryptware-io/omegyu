import Omegyu.Dsl.Creation
import Omegyu.Std.ERC.ERC1967Proxy
import Omegyu.Std.Security.Initializable

/-! # Deploy an initialized proxy with typed arguments

Resolve the forwarding runtime once at assembly. The part that runs behind
the proxy determines the initializer's signature, so a factory passes the
arguments of that part's constructor. An implementation address is a trust
boundary. Pass beneficiaries explicitly because the relay is the
constructor caller.
-/

namespace Omegyu.Std.ERC1967Proxy

structure Image where
  blueprint : Blueprint bootstrap
  verified : compile = .ok blueprint.code

def linked : Except String Image :=
  match built : compile with
  | .error e => .error e
  | .ok code =>
    have ok : ∃ runtime, Compile.link bootstrap runtime = .ok code := by
      unfold compile at built
      obtain ⟨runtime, _, link⟩ := (Except.bind_eq_ok _ _ _).mp built
      exact ⟨runtime, link⟩
    .ok ⟨⟨code, .inr ok⟩, built⟩

/-- Create a proxy of an implementation at a salted address and set it up:
the arguments are those of the constructor of the part behind it. -/
def Image.create3 {V : Ty → Type} {κ ι : Operand} {params : List Operand} (image : Image)
    (_part : Part params ι) (salt : Expr V .u256) (implementation : Expr V .address) :
    Handler V κ (Expr V .address) (params.map Operand.ty) :=
  Handler.ofArgs fun args =>
    image.blueprint.create3 salt implementation ((Initializable.sig params).calldata args)

end Omegyu.Std.ERC1967Proxy
