import Omegyu.Logic.Handler
import Omegyu.Std.Finance.Lending
import Omegyu.Std.Security.Lock.Law
import Omegyu.Std.Security.Restricted.Law
import Omegyu.Std.Finance.Interest.Kink.Law
import Omegyu.Std.Finance.Lending.Risk.Law
import Omegyu.Std.Finance.Shares.Exchange.Law
import Omegyu.Std.Finance.Settlement.Law

/-! # Market identity and the installed call boundary

Substituting the loan token for the oracle in `permitted` broke
`surface_iff`. The original proof passed.
-/

namespace Omegyu.Std.Lending

open Dsl

def read (s : State) : Accounts := s.root Accounts

theorem read_eq (s : State) :
    let p := (Root.of Accounts).place
    read s = {
      supplyAssets := s.get p.fst
      supplyShares := s.get p.snd.fst
      borrowAssets := s.get p.snd.snd.fst
      borrowShares := s.get p.snd.snd.snd.fst
      lastUpdate := s.get p.snd.snd.snd.snd.fst
      deposits := fun a => s.get (p.snd.snd.snd.snd.snd.fst.get a)
      debts := fun a => s.get (p.snd.snd.snd.snd.snd.snd.fst.get a)
      pledges := fun a => s.get (p.snd.snd.snd.snd.snd.snd.snd.fst.get a)
      grants := fun a b => s.get ((p.snd.snd.snd.snd.snd.snd.snd.snd.get a).get b) } := rfl

theorem same {s t : State} (eq : s.storage = t.storage) : read s = read t := by
  obtain ⟨l, _, _⟩ := s
  obtain ⟨r, _, _⟩ := t
  cases l
  cases r
  simp only at eq
  cases eq
  rfl

def params (c : Context) : Parameters := c.immutable Parameters

def permitted (c : Context) (to : Address) (sig : Sig) :=
  (to = (params c).oracle ∧ sig = IOracle.price.sig) ∨
  ((to = (params c).loanToken ∨ to = (params c).collateralToken) ∧
   (sig = IERC20.transferFrom.sig ∨ sig = IERC20.transfer.sig))

theorem surface_iff (entry : Sig) (args : Values entry.params) (c : Context)
    (to : Address) (value : U256) (sig : Sig) :
    (contract.runtime.forCall entry args c).methodsAllowed to value sig ↔ value = 0 ∧ permitted c to sig := by
  change ((to = (params c).oracle ∧ value = 0 ∧ sig ∈ [IOracle.price.sig]) ∨
    (to ∈ [(params c).loanToken, (params c).collateralToken] ∧ value = 0 ∧
      sig ∈ [IERC20.transferFrom.sig, IERC20.transfer.sig])) ↔ _
  simp only [permitted, List.mem_cons, List.not_mem_nil, or_false]
  grind

theorem frame (m : Method contract.immutables) (installed : m ∈ contract.entries)
    (args : Values m.params)
    (c : Context) {o o' : Oracle} (agree : (contract.runtime.forCall m.sig args c).Agree c o o') (s : State) :
    m.call args (c.within o') s = m.call args (c.within o) s :=
  contract.restricted.frame m installed args c agree s

theorem refused : contract.All (Lock.Refused Lock.default) :=
  Contract.all_around fun m _ => Lock.all_refused Lock.default m

theorem routes : contract.entries =
    [IMarket.params.sig.implement (immutable (ι := Parameters)), IMarket.market.sig.implement market,
     IMarket.position.sig.implement position,
     IMarket.isAuthorized.sig.implement (fun owner delegate => book.grants[owner][delegate].load),
     IMarket.borrowRate.sig.implement borrowRate, IMarket.setAuthorization.sig.implement setAuthorization,
     IMarket.accrueInterest.sig.implement accrue, IMarket.supply.sig.implement supply,
     IMarket.withdraw.sig.implement withdraw, IMarket.borrow.sig.implement borrow,
     IMarket.repay.sig.implement repay, IMarket.supplyCollateral.sig.implement supplyCollateral,
     IMarket.withdrawCollateral.sig.implement withdrawCollateral,
     IMarket.liquidate.sig.implement liquidate].map (·.around Lock.all) ∧
    contract.receive = none ∧ contract.pays = false ∧
    contract.calls = [.method IERC20.transferFrom.sig, .method IERC20.transfer.sig,
      .method IOracle.price.sig] := ⟨rfl, rfl, rfl, by decide +kernel⟩

structure Admitted (p : Parameters) : Prop where
  distinct : p.loanToken ≠ p.collateralToken
  assets : p.loanToken ≠ 0 ∧ p.collateralToken ≠ 0 ∧ p.oracle ≠ 0
  ratio : 0 < p.lltv ∧ p.lltv < Interest.wad
  curve : p.curve.Valid

theorem created (p : Parameters) (bound : (Ty.of Parameters).denote) (c : Context) (s post : State)
    (ok : (Fn.apply contract.ctor (toVal p, ())).run c s = .ok (bound, post)) :
    Admitted p ∧ bound = toVal p ∧ read post = { read s with lastUpdate := c.timestamp } ∧
    ∀ a ∈ [p.loanToken, p.collateralToken, p.oracle], c.oracle.hasCode a (s.account c.self a) := by
  change (init (.var (toVal p))).toStmt.run c s = _ at ok
  simp only [init, bind] at ok
  simp only [Parameters.Expr.loanToken, Parameters.Expr.collateralToken, Parameters.Expr.oracle,
    Parameters.Expr.lltv, evm_simp, Values.get] at ok
  simp [evm_simp] at ok
  repeat' first | contradiction | (split at ok <;> try simp [evm_simp] at ok)
  all_goals
    have curve : (Parameters.Expr.curve (.var (toVal p))).eval c = .ok (toVal p.curve) := rfl
    erw [Interest.Kink.validate_iff curve] at ok
    simp only [hasCode, evm_simp, Values.get] at ok
    simp at ok
    simp only [book, evm_simp] at ok
    simp at ok
    obtain ⟨valid, ⟨loan, collateral⟩, price, run⟩ := ok
    obtain ⟨rfl, rfl⟩ := run
    refine ⟨⟨by assumption, ⟨by assumption, by assumption, by assumption⟩,
      ⟨by assumption, by assumption⟩, valid⟩, rfl, ?_, ?_⟩
    · simp [read_eq, evm_simp]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl | rfl)
      · exact loan
      · exact collateral
      · exact price

theorem observations (c : Context) (s : State) (owner delegate : Address)
    (free : s.get Lock.default.place = false) :
    (contract.handler IMarket.params.sig).run c s = .ok (toVal (params c), s) ∧
    (contract.handler IMarket.market.sig).run c s = .ok
      (toVal (Totals.mk (read s).supplyAssets (read s).supplyShares
        (read s).borrowAssets (read s).borrowShares (read s).lastUpdate), s) ∧
    (contract.handler IMarket.position.sig).run owner c s = .ok
      (toVal (Position.mk ((read s).deposits owner) ((read s).debts owner)
        ((read s).pledges owner)), s) ∧
    (contract.handler IMarket.isAuthorized.sig).run owner delegate c s = .ok
      ((read s).grants owner delegate, s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Lock.all_view Lock.default (IMarket.params.sig.implement (immutable (ι := Parameters)))
      rfl () c s free
  · exact Lock.all_view Lock.default (IMarket.market.sig.implement market) rfl () c s free
  · exact Lock.all_view Lock.default (IMarket.position.sig.implement position) rfl (owner, ()) c s free
  · exact Lock.all_view Lock.default (IMarket.isAuthorized.sig.implement
      (fun a b => book.grants[a][b].load)) rfl (owner, delegate, ()) c s free

def rateAt (p : Parameters) (a : Accounts) : Nat :=
  p.curve.quote (Interest.Kink.utilization a.supplyAssets.toNat a.borrowAssets.toNat)

theorem currentRate (c : Context) (s : State) (free : s.get Lock.default.place = false)
    (valid : (params c).curve.Valid) (funded : (read s).borrowAssets ≤ (read s).supplyAssets) :
    ∃ r : U256, (contract.handler IMarket.borrowRate.sig).run c s = .ok (r, s) ∧ r.toNat = rateAt (params c) (read s) := by
  have curve : (Parameters.Expr.curve (.var ((Ty.of Parameters).decode c.immutables))).eval c =
      .ok (toVal (params c).curve) := rfl
  obtain ⟨r, ok, price⟩ := Interest.Kink.rate_total curve valid funded s
  refine ⟨r, ?_, price⟩
  refine (Lock.all_view Lock.default (IMarket.borrowRate.sig.implement borrowRate) rfl () c s free).trans ?_
  simp only [borrowRate, book, evm_simp]
  exact ok

def ValidAccount (c : Context) (a : Address) := a ≠ 0 ∧ a ≠ c.self

def Authorized (c : Context) (a : Accounts) (owner receiver : Address) : Prop :=
  ValidAccount c owner ∧ ValidAccount c receiver ∧ (c.caller = owner ∨ a.grants owner c.caller)

theorem authorize_ok {ι : Operand} {c : Context} {s post : State} {owner receiver : Address}
    {ρ : Ty} {k : Unit → Stmt Ty.denote ι ρ} {r : ρ.denote}
    (ok : (authorize (.var owner) (.var receiver) ρ k).run c s = .ok (r, post)) :
    Authorized c (read s) owner receiver ∧ (k ()).run c s = .ok (r, post) := by
  simp only [authorize, account, bind] at ok
  simp only [book, evm_simp] at ok
  simp [evm_simp] at ok
  obtain ⟨first, second, _, test, run⟩ := ok
  rcases test with ⟨_, allowed, rfl⟩ | ⟨own, rfl⟩
  · exact ⟨⟨first, second, .inr allowed⟩, run⟩
  · exact ⟨⟨first, second, .inl own⟩, run⟩

theorem grant (c : Context) (s post : State) (d : Address) (on : Bool)
    (ok : (contract.handler IMarket.setAuthorization.sig).run d on c s = .ok ((), post)) :
    ValidAccount c c.caller ∧ ValidAccount c d ∧
    read post = { read s with grants := fun owner delegate =>
      if owner = c.caller ∧ delegate = d then on else (read s).grants owner delegate } ∧
    post.others = s.others ∧ post.get Lock.default.place = false ∧
    post.logs = ⟨Event.Authorization.decl, (c.caller, d, on, ())⟩ :: s.logs := by
  obtain ⟨_, free, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IMarket.setAuthorization.sig.implement setAuthorization) (by decide)
    (args := (d, on, ())) (value := ()) ok
  simp only [setAuthorization, account, book, evm_simp] at ran
  simp [evm_simp] at ran
  obtain ⟨who, other, rfl⟩ := ran
  refine ⟨who, other, ?_, rfl, free, rfl⟩
  simp [read_eq, evm_simp, Lock.default]

end Omegyu.Std.Lending
