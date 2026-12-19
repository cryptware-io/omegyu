import Omegyu.Std.ERC.UUPS.Law
import Omegyu.Std.ERC.ERC1967Proxy.Deployment

/-!
# The initializer as executed by an installed implementation

The world must resolve the candidate code at the address supplied to
the proxy. The implementation must dispatch initialize(address) to the
UUPS initializer. No assumption about a successful external receipt
substitutes for that method running.

With a passing control, encoding zero in place of the provided owner
broke `parameters`, required by `bootstrapped`.
-/

namespace Omegyu.Std.UUPS

def start : Method Self := module.handler IInitializeOwner.«initialize».sig

theorem parameters (admin : Address) :
    request admin = .method start.sig [admin.toWord] := rfl

/-- The contract installs its own address and routes `initialize(address)`
to the UUPS initializer alone. -/
def Routes (C : Contract) : Prop := ERC1967Proxy.Routed C start

open ERC1967Proxy

def entering (s : State) (target admin : Address) : State :=
  (upgraded s target).record (.delegate target (initializer admin).data.toList)

theorem bootstrapped (c : Context) (s post : State) (target admin : Address)
    (impl : Contract) (w : World) (depth : Nat)
    (oracle : c.oracle = w.oracle (depth + 1))
    (installed : w.lookup target ((entering s target admin).account c.self target) =
      some impl.respond)
    (routes : Routes impl) (fresh : s.get location.snd = 0)
    (ok : (Fn.apply bootstrap.ctor (target, (initializer admin).data.toList, ())).run c s =
      .ok ((), post)) :
    active post = target ∧ admin ≠ 0 ∧ post.get location.fst = admin ∧
    post.get location.snd = 0 ∧ post.get Initializable.version.place = 1 ∧ post.logs =
      ⟨Initializable.Event.Initialized.decl, (1, ())⟩ ::
      ⟨Ownable.Event.OwnershipTransferred.decl, (0, admin, ())⟩ ::
      ⟨IERC1967.Event.Upgraded.decl, (target, ())⟩ :: s.logs := by
  obtain ⟨same, frame, _, _, _, h⟩ :=
    invoked c s post target impl start (admin, ()) w depth oracle installed routes
      (by decide) (by exact (by decide : 4 + 32 * 1 < 2 ^ 256)) ok
  have empty : (entering s target admin).get location.snd = 0 := by
    simpa [entering, upgraded, location, evm_simp] using fresh
  obtain ⟨-, -, valid, -, ver, owner, pending, logs, -⟩ :=
    UUPS.initialized frame _ admin post empty h
  exact ⟨same, valid, owner, pending, ver, logs⟩

end Omegyu.Std.UUPS
