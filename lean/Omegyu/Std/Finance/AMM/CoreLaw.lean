import Omegyu.Logic.Handler
import Omegyu.Std.Finance.AMM
import Omegyu.Std.Finance.AMM.Pricing
import Omegyu.Std.Security.Lock.Law
import Omegyu.Std.ERC.ERC20.Law
import Omegyu.Std.Security.Restricted.Law
import Omegyu.Std.Finance.Settlement.Law

/-! # Installed pool, immutable pair and escrow accounting -/

namespace Omegyu.Std.AMM

open Settlement

def tokenAt := (Root.of ERC20.State).place
def reserve (s : State) (d : Side) : U256 := s.get d.reserve.place
def supply (s : State) : U256 := ERC20.supply s tokenAt
def held (s : State) (who : Address) : U256 := ERC20.balance s tokenAt who
def asset (c : Context) : Side → Address
  | .x => (pair c).tokenX
  | .y => (pair c).tokenY

structure Trusted (book : Ledger) (c : Context) : Prop where
  valid : (pair c).curve.Valid
  tokens : ∀ d, Faithful book c (asset c d)
  apart : (pair c).tokenX ≠ (pair c).tokenY
  outside : c.caller ≠ c.self

theorem Trusted.separate {book c} (h : Trusted book c) (d : Side) :
    asset c d ≠ asset c d.other := by
  cases d
  · exact h.apart
  · exact h.apart.symm

/-- External balances cover recorded reserves. Direct transfers can create surplus. -/
def Backed (book : Ledger) (c : Context) (s : State) : Prop :=
  ∀ d, (reserve s d).toNat ≤ book (asset c d) (s.others (asset c d)) c.self

theorem routes : contract.entries =
    ([IPool.pair.sig.implement (immutable (ι := Pair)),
      IPool.reserveX.sig.implement Side.x.reserve.ref.load,
      IPool.reserveY.sig.implement Side.y.reserve.ref.load, IPool.seed.sig.implement seed,
      IPool.joinPool.sig.implement joinPool, IPool.exitPool.sig.implement exitPool,
      IPool.swapXForY.sig.implement (swap .x), IPool.swapYForX.sig.implement (swap .y)] ++
      (ERC20.module (ι := Pair) shares {metadata := some ⟨"Pool Share", "LP", 18⟩}).methods).map
        (·.around Lock.all) ∧ contract.receive = none ∧
    contract.calls = [.method IERC20.transferFrom.sig, .method IERC20.transfer.sig] ∧
    contract.pays = false := ⟨rfl, rfl, by decide +kernel, rfl⟩

theorem refused : contract.All (Lock.Refused Lock.default) :=
  Contract.all_around fun m _ => Lock.all_refused Lock.default m

theorem frame (m : Method contract.immutables) (installed : m ∈ contract.entries)
    (args : Values m.params)
    (c : Context) {o o' : Oracle} (agree : (Settlement.surface
      [(pair c).tokenX, (pair c).tokenY]).Agree c o o') (s : State) :
    m.call args (c.within o') s = m.call args (c.within o) s :=
  contract.restricted.frame m installed args c agree s

variable (c : Context) (s post : State)

theorem created (p : Pair) (bound : (Ty.of Pair).denote)
    (ok : (Fn.apply contract.ctor (toVal p, ())).run c s = .ok (bound, post)) :
    p.tokenX < p.tokenY ∧ p.tokenX ≠ 0 ∧ p.curve.Valid ∧
    c.oracle.hasCode p.tokenX (s.account c.self p.tokenX) ∧
    c.oracle.hasCode p.tokenY (s.account c.self p.tokenY) ∧ bound = toVal p ∧ post = s := by
  change (init (.var (toVal p))).toStmt.run c s = _ at ok
  simp only [init, bind, pure] at ok
  simp only [Pair.Expr.tokenX, Pair.Expr.tokenY, Pair.Expr.curve, evm_simp, Values.get] at ok
  simp at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i ordered nonzero
  erw [Curve.validate_iff p.curve] at ok
  obtain ⟨valid, tail⟩ := ok
  simp [hasCode, evm_simp] at tail
  obtain ⟨hx, hy, rfl, rfl⟩ := tail
  exact ⟨ordered, nonzero, valid, hx, hy, rfl, rfl⟩

theorem observations (free : s.get Lock.default.place = false) :
    (contract.handler IPool.pair.sig).run c s = .ok (toVal (pair c), s) ∧
    (contract.handler IPool.reserveX.sig).run c s = .ok (reserve s .x, s) ∧
    (contract.handler IPool.reserveY.sig).run c s = .ok (reserve s .y, s) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Lock.all_view Lock.default (IPool.pair.sig.implement (immutable (ι := Pair))) rfl () c s free
  · exact Lock.all_view Lock.default (IPool.reserveX.sig.implement Side.x.reserve.ref.load) rfl () c s free
  · exact Lock.all_view Lock.default (IPool.reserveY.sig.implement Side.y.reserve.ref.load) rfl () c s free

structure Same (s post : State) : Prop where
  reserves : ∀ d, reserve post d = reserve s d
  total : supply post = supply s
  balances : ∀ who, held post who = held s who

theorem unchanged {s post : State} (same : post.storage = s.storage) : Same s post := by
  constructor
  · intro d
    cases d <;> simp [reserve, Side.reserve, evm_simp, State.read, State.region, same]
  · simp [supply, tokenAt, ERC20.supply, evm_simp, State.read, State.region, same]
  · intro who
    simp [held, tokenAt, ERC20.balance, ERC20.balancesAt, evm_simp, State.read, State.region, same]

theorem asset_eval (d : Side) :
    (d.token (V := Ty.denote) (.var ((Ty.of Pair).decode c.immutables))).eval c =
      .ok (asset c d) := by
  cases d <;> rfl

end Omegyu.Std.AMM
