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
    (proxy info).entries = Initializable.entry (minted info) ::
      (fixed info).entries ∧ (proxy info).receive = none ∧ (proxy info).calls = [] :=
  ⟨rfl, rfl, rfl⟩

theorem initialized (info : ERC20.Metadata) {c : Context} {s post : State}
    {recipient : Address} {amount : U256}
    (empty : supply s = 0) (unfunded : balance s recipient = 0)
    (ok : ((proxy info).handler (Initializable.sig [Address, U256])).run recipient amount c s =
      .ok ((), post)) :
    c.oracle.hasCode c.self (s.account c.self c.self) = false ∧
    s.get Initializable.version.place = 0 ∧ post.get Initializable.version.place = 1 ∧
    recipient ≠ 0 ∧ supply post = amount ∧ balance post recipient = amount := by
  obtain ⟨dead, zero, one, mid, done, rfl⟩ :=
    Initializable.initialized (κ := .unit) (minted info) (recipient, amount, ()) ok
  refine ⟨dead, zero, one, ?_⟩
  simp [supply, balance, ERC20.supply, ERC20.balance, ERC20.balancesAt, ledger, evm_simp]
    at empty unfunded
  change (ERC20.mint ERC20.state (.var recipient) (.var amount)).toUnit.run c _ = _ at done
  simp [ERC20.mint, Initializable.version, evm_simp, empty, unfunded, BitVec.isLt] at done
  obtain ⟨valid, rfl⟩ := done
  simp_all [supply, balance, ERC20.supply, ERC20.balance, ERC20.balancesAt, ledger,
    Initializable.completed, Initializable.version, evm_simp]

end Omegyu.Std.Token
