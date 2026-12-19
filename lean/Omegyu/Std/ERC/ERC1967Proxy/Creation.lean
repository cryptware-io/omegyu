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

/-- Deploy a proxy at a salted address. Pass the part used to build its
initializer. Shared implementation immutables take no proxy arguments. -/
def Image.create3 {V : Ty → Type} {κ : Operand} {params : List Operand} (image : Image)
    (_part : Part params .unit) (salt : Expr V .u256) (implementation : Expr V .address) :
    Handler V κ (Expr V .address) (params.map Operand.ty) :=
  Handler.ofArgs fun args =>
    image.blueprint.create3 salt implementation ((Initializable.sig params).calldata args)

end Omegyu.Std.ERC1967Proxy
