import Examples.Assets.Escrow
import Omegyu.Logic.Handler
import Omegyu.Compile.Law.Inventory
import Omegyu.Std.Finance.Settlement.Law
import Omegyu.Std.Security.Lock.Law
import Omegyu.Std.Security.Restricted.Law

/-!
# Escrow authorization and settlement

The token must honor `Settlement.Faithful` for the ledger in each payment
law. Only the two ERC-20 methods at the configured token are in scope.
A stranger's early settlement fails independently of that assumption.

The mutation controls passed. Making funding payable broke `routes`.
Removing the lock broke `refused_while_held`. Swapping the constructor's
buyer and seller broke `configured`. Constant getters broke `public_terms`
and `balance`. Replacing the credit on top-up broke `funding`. Paying
the wrong party or amount, delaying expiry or retaining the credit broke
`settlement`. Reversing the buyer check broke `reject_stranger`. Using the
buyer as the token failed the call policy on `contract`. Widening the
policy broke `payment_frame`. Changing the decoded terms or stored
credit broke the field and storage lemmas.
-/

namespace Examples.Escrow

open Omegyu Omegyu.Std

theorem routes : Compile.Dispatch contract
    [{ IEscrow.terms.sig with mutability := .view },
     { IEscrow.balance.sig with mutability := .view },
     { IEscrow.fund.sig with mutability := .nonpayable },
     { IEscrow.settle.sig with mutability := .nonpayable }] :=
  { methods := rfl, receive := rfl }

theorem refused_while_held :
    contract.All fun m => m.mutability ≠ .view → Lock.Refused Lock.default m :=
  Contract.all_around fun m _ writes => Lock.mutations_refused Lock.default m writes

variable {c : Context} {s post : State}

theorem configured (token seller : Address) (expiry : U256)
    (valid : token ≠ 0 ∧ seller ≠ 0 ∧ seller ≠ c.self ∧ c.timestamp < expiry) :
    (Fn.apply contract.ctor (token, seller, expiry, ())).run c s =
      .ok ((token, c.caller, seller, expiry, ()), s) := by
  change (setup (.var token) (.var seller) (.var expiry)).toStmt.run c s = _
  unfold setup Code.toStmt
  erw [Code.bind_apply]
  obtain ⟨a, b, d, t⟩ := valid
  change token ≠ 0#160 at a
  change seller ≠ 0#160 at b
  simp [evm_simp, a, b, d, t]
  rfl

theorem public_terms :
    (contract.handler IEscrow.terms.sig).run c s = .ok (toVal (c.immutable Terms), s) := rfl

theorem balance :
    (contract.handler IEscrow.balance.sig).run c s = .ok (s.get held.place, s) := rfl

private theorem reads_buyer :
    (Terms.Expr.buyer (.var ((Ty.of Terms).decode c.immutables))).eval c =
      .ok (c.immutable Terms).buyer := rfl

private theorem reads_expiry :
    (Terms.Expr.expiry (.var ((Ty.of Terms).decode c.immutables))).eval c =
      .ok (c.immutable Terms).expiry := rfl

private theorem reads_token :
    (Terms.Expr.token (.var ((Ty.of Terms).decode c.immutables))).eval c =
      .ok (c.immutable Terms).token := rfl

private theorem reads_seller :
    (Terms.Expr.seller (.var ((Ty.of Terms).decode c.immutables))).eval c =
      .ok (c.immutable Terms).seller := rfl

private theorem credit {s s' : State} {amount : U256}
    (same : s'.storage = (s.set held.place amount).storage) :
    s'.get held.place = amount := by
  have eq : s'.get held.place = (s.set held.place amount).get held.place := by
    change @Ty.decodeAt .u256 (fun i => s'.storage _) 0 = _
    rw [same]
    rfl
  rw [eq]
  exact State.read_write_same s held.region held.name [] .u256 amount trivial

theorem funding {book : Settlement.Ledger}
    (faithful : Settlement.Faithful book c (c.immutable Terms).token) (amount : U256)
    (ok : (contract.handler IEscrow.fund.sig).run amount c s = .ok ((), post)) :
    c.caller = (c.immutable Terms).buyer ∧ c.timestamp < (c.immutable Terms).expiry ∧ amount ≠ 0 ∧
    (post.get held.place).toNat = (s.get held.place).toNat + amount.toNat ∧
    Settlement.Balances book c s post [⟨.caller, (c.immutable Terms).token, c.self, amount⟩] ∧
    post.get Lock.default.place = false := by
  obtain ⟨_, free, after, ran, rfl⟩ := Lock.all_write Lock.default
    (IEscrow.fund.sig.implement impl.fund) (by decide)
    (args := (amount, ())) (value := ()) (c := c) (s := s) (post := post) ok
  change (impl.fund (.var amount)).toUnit.run c (s.set Lock.default.place true) =
    .ok ((), after) at ran
  dsimp only [impl, Code.toUnit] at ran
  erw [Code.bind_apply] at ran
  simp only [Settlement.collect, evm_simp] at ran
  simp [evm_simp, reads_buyer, reads_expiry, held, Lock.default] at ran
  obtain ⟨buyer, time, positive, _, ⟨fits, rfl⟩, paid⟩ := ran
  rw [Settlement.pay_ok] at paid
  simp [reads_token, evm_simp] at paid
  obtain ⟨x, ack, rfl⟩ := paid
  obtain ⟨same, _, _, balances⟩ := faithful.transfer _ _ _ rfl ack
  refine ⟨buyer, time, positive, ?_, balances.frame rfl rfl, free⟩
  erw [credit (s := s) (amount := s.get held.place + amount) same]
  exact BitVec.toNat_add_of_lt fits


def recipient (c : Context) : Address :=
  if (c.immutable Terms).expiry ≤ c.timestamp then (c.immutable Terms).buyer else (c.immutable Terms).seller

/-- With a faithful token, settlement pays the entire credit to the seller
before expiry or to the buyer after expiry. Only the buyer can settle early. -/
theorem settlement {book : Settlement.Ledger}
    (faithful : Settlement.Faithful book c (c.immutable Terms).token)
    (ok : (contract.handler IEscrow.settle.sig).run c s = .ok ((), post)) :
    ((c.immutable Terms).expiry ≤ c.timestamp ∨ c.caller = (c.immutable Terms).buyer) ∧
    s.get held.place ≠ 0 ∧ post.get held.place = 0 ∧
    Settlement.Balances book c s post
      [⟨.contract, (c.immutable Terms).token, recipient c, s.get held.place⟩] ∧
    post.get Lock.default.place = false := by
  obtain ⟨_, free, after, ran, rfl⟩ := Lock.all_write Lock.default
    (IEscrow.settle.sig.implement impl.settle) (by decide)
    (args := ()) (value := ()) (c := c) (s := s) (post := post) ok
  change (Code.toUnit (V := Ty.denote) impl.settle).run c (s.set Lock.default.place true) =
    .ok ((), after) at ran
  dsimp only [impl, Code.toUnit] at ran
  erw [Code.bind_apply] at ran
  simp only [evm_simp] at ran
  simp [evm_simp, reads_buyer, reads_expiry, reads_seller, held, Lock.default] at ran
  obtain ⟨allowed, positive, who, before, choice, paid⟩ := ran
  have selected : who = recipient c ∧ before = (s.set Lock.default.place true).set held.place 0 := by
    rcases choice with ⟨time, rfl, rfl⟩ | ⟨time, rfl, rfl⟩
    · exact ⟨(ite_eq_left time).symm, rfl⟩
    · have early : ¬(c.immutable Terms).expiry ≤ c.timestamp := by bv_omega
      exact ⟨(ite_eq_right early).symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := selected
  rw [Settlement.pay_ok] at paid
  simp [reads_token, evm_simp] at paid
  obtain ⟨x, ack, rfl⟩ := paid
  obtain ⟨same, _, _, balances⟩ := faithful.transfer _ _ _ rfl ack
  exact ⟨allowed.imp_right And.right, positive, credit (s := s) same, balances.frame rfl rfl, free⟩


/-- Before expiry no other caller can start a payout, even with an
untrusted token. -/
theorem reject_stranger (early : c.timestamp < (c.immutable Terms).expiry)
    (other : c.caller ≠ (c.immutable Terms).buyer) (free : s.get Lock.default.place = false) :
    (contract.handler IEscrow.settle.sig).run c s = .error (.error Error.NotBuyer.decl []) := by
  refine (Lock.holding_call Lock.default Lock.mutations rfl
    (IEscrow.settle.sig.implement impl.settle) (by decide) () c s free).trans ?_
  have stop : (Code.toUnit (V := Ty.denote) impl.settle).run c
      (s.set Lock.default.place true) = .error (.error Error.NotBuyer.decl []) := by
    dsimp only [impl, Code.toUnit]
    erw [Code.bind_apply]
    have unpaid : ¬(c.immutable Terms).expiry ≤ c.timestamp := by bv_omega
    simp [evm_simp, reads_buyer, reads_expiry, unpaid, other]
  exact congrArg (Except.map (fun v => (v.1, v.2.set Lock.default.place false))) stop

/-- Changing any other external response leaves every installed method's
outcome unchanged, including reverts. -/
theorem payment_frame (m : Method contract.immutables) (installed : m ∈ contract.entries)
    (args : Values m.params)
    {o o' : Oracle} (agree : (Surface.methods (c.immutable Terms).token
      [IERC20.transferFrom.sig, IERC20.transfer.sig]).Agree c o o') :
    m.call args (c.within o') s = m.call args (c.within o) s :=
  contract.restricted.frame m installed args c agree s

end Examples.Escrow
