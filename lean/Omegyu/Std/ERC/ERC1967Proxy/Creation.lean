import Omegyu.Dsl.Creation
import Omegyu.Std.ERC.ERC1967Proxy
import Omegyu.Std.Security.Initializable

/-! # Deploy an initialized proxy with typed arguments

Resolve the forwarding runtime once at assembly. The plan determines
the initializer signature. An implementation address is a trust boundary.
Pass beneficiaries explicitly because the relay is the constructor caller.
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

def Image.create3 {V ts} (image : Image) (plan : Initializable.Plan ts)
    (salt : Expr V .u256) (implementation : Expr V .address) :
    Handler V (Expr V .address) ts :=
  Handler.ofArgs fun args => image.blueprint.create3 salt implementation (plan.sig.calldata args)

end Omegyu.Std.ERC1967Proxy
