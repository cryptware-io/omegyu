import Omegyu.Logic.Handler
import Omegyu.Std.ERC.Token.Law
import Omegyu.Std.ERC.Token.Proxy
import Omegyu.Std.Security.Initializable.Law

/-! # Fixed-supply issuance through an installed initializer

With a passing control, minting to the caller broke `initialized`.
Omitting metadata broke `proxy_routes`.
-/

namespace Omegyu.Std.Token

theorem proxy_routes (info : ERC20.Metadata) :
    (proxy info).entries = (plan info).entry ::
      (fixed info).entries ∧ (proxy info).receive = none ∧ (proxy info).calls = [] :=
  ⟨rfl, rfl, rfl⟩

theorem initialized (info : ERC20.Metadata) {c : Context} {s post : State}
    {recipient : Address} {amount : U256}
    (empty : supply s = 0) (unfunded : balance s recipient = 0)
    (ok : ((proxy info).handler (plan info).sig).run recipient amount c s = .ok ((), post)) :
    c.oracle.hasCode c.self (s.account c.self c.self) = false ∧
    s.get Initializable.version.place = 0 ∧ post.get Initializable.version.place = 1 ∧
    recipient ≠ 0 ∧ supply post = amount ∧ balance post recipient = amount := by
  let args : Args Ty.denote [.address, .u256] := (.var recipient, .var amount, ())
  let body := (Initializable.run args (plan info).parts).toUnit
  change (Initializable.start body).toUnit.run c s = .ok ((), post) at ok
  obtain ⟨dead, zero, mid, done, rfl⟩ := Initializable.began ok
  refine ⟨dead, zero, Initializable.completed_version _ _, ?_⟩
  simp [supply, balance, ERC20.supply, ERC20.balance, ERC20.balancesAt, ledger, evm_simp]
    at empty unfunded
  simp [body, plan, args, Initializable.run, ERC20.issued, ERC20.mint,
    Initializable.version, evm_simp, empty, unfunded, BitVec.isLt] at done
  obtain ⟨valid, rfl⟩ := done
  simp_all [supply, balance, ERC20.supply, ERC20.balance, ERC20.balancesAt, ledger,
    Initializable.completed, Initializable.version, evm_simp]

end Omegyu.Std.Token
