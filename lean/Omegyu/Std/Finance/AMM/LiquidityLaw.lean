import Omegyu.Std.Finance.AMM.CoreLaw

/-! # Exact liquidity shares and two-sided settlement -/

namespace Omegyu.Std.AMM

open Settlement

structure Added (book : Ledger) (c : Context) (s post : State) (l x y : U256) : Prop where
  positive : 0 < x ∧ 0 < y
  reserveX : (reserve post .x).toNat = (reserve s .x).toNat + x.toNat
  reserveY : (reserve post .y).toNat = (reserve s .y).toNat + y.toNat
  limits : Fits (pair c).curve .x (reserve post .x) ∧ Fits (pair c).curve .y (reserve post .y)
  minted : (supply post).toNat = (supply s).toNat + l.toNat
  credit : (held post c.caller).toNat = (held s c.caller).toNat + l.toNat
  others : ∀ who, who ≠ c.caller → held post who = held s who
  paid : Balances book c s post [⟨.caller, asset c .x, c.self, x⟩,
      ⟨.caller, asset c .y, c.self, y⟩]
  logged : post.logs.head? = some ⟨Event.Added.decl, (c.caller, l, x, y, ())⟩
  released : post.get Lock.default.place = false

private theorem accounted {s post issued : State} {x y : U256}
    (kept : Same issued post)
    (frame : ∀ {τ : Ty} (q : Place (.value τ)), ¬q.Within (ERC20.balancesAt tokenAt) →
      ¬q.Within tokenAt.fst → issued.get q =
        (((s.set Lock.default.place true).set Side.x.reserve.place x).set
          Side.y.reserve.place y).get q) :
    reserve post .x = x ∧ reserve post .y = y := by
  rw [kept.reserves, kept.reserves]
  constructor
  · have eq := frame Side.x.reserve.place
      (by simp [Place.Within, ERC20.balancesAt, tokenAt, Side.reserve, evm_simp])
      (by simp [Place.Within, tokenAt, Side.reserve, evm_simp])
    simpa [reserve, Side.reserve, evm_simp] using eq
  · have eq := frame Side.y.reserve.place
      (by simp [Place.Within, ERC20.balancesAt, tokenAt, Side.reserve, evm_simp])
      (by simp [Place.Within, tokenAt, Side.reserve, evm_simp])
    simpa [reserve, Side.reserve, evm_simp] using eq

variable {book : Ledger} (c : Context) (s post : State) (trust : Trusted book c)
include trust

private theorem provided {l x y : U256} {amount : Expr Ty.denote .u256}
    (eval : amount.eval c = .ok l)
    (ok : (provide amount (.var x) (.var y)).toUnit.run c (s.set Lock.default.place true) =
      .ok ((), post)) :
    Added book c s (post.set Lock.default.place false) l x y := by
  simp only [provide, bind] at ok
  simp only [collect, evm_simp] at ok
  simp [Lock.default, Side.reserve] at ok
  obtain ⟨hx, hy, _, ⟨fx, rfl⟩, _, ⟨fy, rfl⟩, check⟩ := ok
  obtain ⟨cx, check⟩ := size_ok check
  obtain ⟨cy, rest⟩ := size_ok check
  simp only [evm_simp] at rest
  obtain ⟨issued, minted, ran⟩ := ERC20.mint_ok rfl rfl eval rest
  change ERC20.Minted _ issued tokenAt c.caller l at minted
  simp only [evm_simp] at ran
  erw [pay_ok] at ran
  simp [Pair.Expr.tokenX, Values.get, evm_simp] at ran
  obtain ⟨first, ax, next⟩ := ran
  erw [pay_ok] at next
  simp [Pair.Expr.tokenY, Values.get, evm_simp, eval] at next
  obtain ⟨after, ay, rfl⟩ := next
  obtain ⟨same, _, _, _, money⟩ :=
    exchange ax ay (trust.tokens .x) (trust.tokens .y) trust.apart
  let final := (after.log ⟨Event.Added.decl, (c.caller, l, x, y, ())⟩).set Lock.default.place false
  have keep := unchanged (post := final) same
  obtain ⟨rx, ry⟩ := accounted (s := s) (x := reserve s .x + x) (y := reserve s .y + y)
    keep minted.frame
  refine ⟨⟨hx, hy⟩, ?_, ?_, ?_, ?_, ?_, ?_, money.frame minted.external.symm rfl, rfl,
    by simp [evm_simp]⟩
  · rw [rx, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt fx
  · rw [ry, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt fy
  · rw [rx, ry]
    exact ⟨cx, cy⟩
  · rw [keep.total]
    simpa [supply, tokenAt, ERC20.supply, evm_simp] using minted.supplied
  · rw [keep.balances]
    simpa [held, tokenAt, ERC20.balance, ERC20.balancesAt, evm_simp] using minted.credited
  · intro who ne
    rw [keep.balances]
    simpa [held, tokenAt, ERC20.balance, ERC20.balancesAt, evm_simp] using minted.others who ne

theorem seeded (x y deadline : U256)
    (ok : (contract.handler IPool.seed.sig).run x y deadline c s = .ok ((), post)) :
    c.timestamp ≤ deadline ∧ supply s = 0 ∧ Added book c s post 1000000000000000000 x y := by
  have unit : initialShares = 1000000000000000000 := by decide +kernel
  rw [← unit]
  obtain ⟨_, _, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IPool.seed.sig.implement seed) (by decide) (args := (x, y, deadline, ())) (value := ()) ok
  simp only [seed, shares, Deadline.before, evm_simp] at ran
  simp [Lock.default, evm_simp] at ran
  obtain ⟨time, empty, paid⟩ := ran
  exact ⟨time, empty, provided c s mid trust (amount := .const initialShares) rfl paid⟩

theorem joined (l maxX maxY deadline : U256)
    (ok : (contract.handler IPool.joinPool.sig).run l maxX maxY deadline c s = .ok ((), post)) :
    c.timestamp ≤ deadline ∧ 0 < supply s ∧
    ∃ x y, Added book c s post l x y ∧ x ≤ maxX ∧ y ≤ maxY ∧
      x.toNat = (l.toNat * (reserve s .x).toNat + ((supply s).toNat - 1)) / (supply s).toNat ∧
      y.toNat = (l.toNat * (reserve s .y).toNat + ((supply s).toNat - 1)) / (supply s).toNat := by
  obtain ⟨_, _, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IPool.joinPool.sig.implement joinPool) (by decide)
    (args := (l, maxX, maxY, deadline, ())) (value := ()) ok
  simp only [joinPool, shares, Deadline.before, evm_simp] at ran
  simp [Lock.default, Side.reserve, evm_simp] at ran
  obtain ⟨time, live, x, priceX, y, priceY, mx, my, paid⟩ := ran
  exact ⟨time, live, x, y, provided c s mid trust (amount := .var l) rfl paid, mx, my,
    (Math.mulDivUp_ok rfl rfl rfl priceX).2, (Math.mulDivUp_ok rfl rfl rfl priceY).2⟩

structure Removed (book : Ledger) (c : Context) (s post : State) (l x y : U256) : Prop where
  positive : 0 < x ∧ 0 < y
  reserveX : (reserve post .x).toNat + x.toNat = (reserve s .x).toNat
  reserveY : (reserve post .y).toNat + y.toNat = (reserve s .y).toNat
  burned : (supply post).toNat + l.toNat = (supply s).toNat
  debit : (held post c.caller).toNat + l.toNat = (held s c.caller).toNat
  others : ∀ who, who ≠ c.caller → held post who = held s who
  paid : Balances book c s post [⟨.contract, asset c .x, c.caller, x⟩,
      ⟨.contract, asset c .y, c.caller, y⟩]
  logged : post.logs.head? = some ⟨Event.Removed.decl, (c.caller, l, x, y, ())⟩
  released : post.get Lock.default.place = false

theorem exited (l minX minY deadline : U256)
    (ok : (contract.handler IPool.exitPool.sig).run l minX minY deadline c s = .ok ((), post)) :
    c.timestamp ≤ deadline ∧ 0 < supply s ∧
    ∃ x y, Removed book c s post l x y ∧ minX ≤ x ∧ minY ≤ y ∧
      x.toNat = l.toNat * (reserve s .x).toNat / (supply s).toNat ∧
      y.toNat = l.toNat * (reserve s .y).toNat / (supply s).toNat := by
  obtain ⟨_, released, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IPool.exitPool.sig.implement exitPool) (by decide)
    (args := (l, minX, minY, deadline, ())) (value := ()) ok
  have ran := Method.call_ok ran
  simp only [exitPool, shares, Deadline.before, evm_simp] at ran
  simp [Lock.default, Side.reserve, evm_simp] at ran
  obtain ⟨time, live, x, priceX, y, priceY, mx, my, hx, hy, _, ⟨fx, rfl⟩, _, ⟨fy, rfl⟩, rest⟩ := ran
  refine ⟨time, live, x, y, ?_, mx, my, (Math.mulDiv_ok rfl rfl rfl priceX).2,
    (Math.mulDiv_ok rfl rfl rfl priceY).2⟩
  obtain ⟨issued, burned, payment⟩ := ERC20.burn_ok rfl rfl rfl rest
  change ERC20.Burned _ issued tokenAt c.caller l at burned
  simp only [evm_simp] at payment
  erw [pay_ok] at payment
  simp [Pair.Expr.tokenX, Values.get, evm_simp] at payment
  obtain ⟨first, ax, next⟩ := payment
  erw [pay_ok] at next
  simp [Pair.Expr.tokenY, Values.get, evm_simp] at next
  obtain ⟨after, ay, rfl⟩ := next
  obtain ⟨same, _, _, _, money⟩ :=
    exchange ax ay (trust.tokens .x) (trust.tokens .y) trust.apart
  let final := (after.log ⟨Event.Removed.decl, (c.caller, l, x, y, ())⟩).set Lock.default.place false
  have keep := unchanged (post := final) same
  obtain ⟨rx, ry⟩ := accounted (s := s) (x := reserve s .x - x) (y := reserve s .y - y)
    keep burned.frame
  have sub (a b : U256) (enough : b.toNat ≤ a.toNat) :
      (a - b).toNat + b.toNat = a.toNat := by bv_omega
  refine ⟨⟨hx, hy⟩, ?_, ?_, ?_, ?_, ?_, money.frame burned.external.symm rfl, rfl, released⟩
  · rw [rx]; exact sub _ _ fx
  · rw [ry]; exact sub _ _ fy
  · rw [keep.total]
    simpa [supply, tokenAt, ERC20.supply, evm_simp] using burned.supplied
  · rw [keep.balances]
    simpa [held, tokenAt, ERC20.balance, ERC20.balancesAt, evm_simp] using burned.debited
  · intro who ne
    rw [keep.balances]
    simpa [held, tokenAt, ERC20.balance, ERC20.balancesAt, evm_simp] using burned.others who ne

end Omegyu.Std.AMM
