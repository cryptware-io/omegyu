import Omegyu.Std.Finance.Lending.MarketLaw

/-! # Liquidation proceeds, collateral exhaustion and shared loss -/

namespace Omegyu.Std.Lending

open Dsl
open Settlement

attribute [-evm_simp] received

set_option maxRecDepth 4096

/-- A write-off is confined to the liquidated borrower. It reduces
both sides of the market by the same amount. -/
structure Liquidated (a b : Accounts) (borrower : Address) (paid shares seized loss lost : U256) :
    Prop where
  pledge : (b.pledges borrower).toNat + seized.toNat = (a.pledges borrower).toNat
  exhausted : lost = 0 ∨ b.pledges borrower = 0
  settled : b.pledges borrower = 0 → b.debts borrower = 0
  units : (b.debts borrower).toNat + lost.toNat + shares.toNat = (a.debts borrower).toNat
  sharesOut : b.borrowShares.toNat + lost.toNat + shares.toNat = a.borrowShares.toNat
  empty : b.borrowAssets = 0 ↔ b.borrowShares = 0
  loan : b.borrowAssets.toNat + loss.toNat ≤ a.borrowAssets.toNat
  covered : a.borrowAssets.toNat ≤ b.borrowAssets.toNat + loss.toNat + paid.toNat
  rounding : b.borrowAssets.toNat + loss.toNat + paid.toNat ≤ a.borrowAssets.toNat + 1
  writeOff : b.supplyAssets.toNat + loss.toNat = a.supplyAssets.toNat
  lossRule : loss.toNat = min
    (Risk.ceil (lost.toNat * (b.borrowAssets.toNat + loss.toNat))
      (b.borrowShares.toNat + lost.toNat))
    (b.borrowAssets.toNat + loss.toNat - if b.borrowShares = 0 then 0 else 1)
  frame : b = { a with
    supplyAssets := b.supplyAssets
    borrowAssets := b.borrowAssets
    borrowShares := b.borrowShares
    debts := Function.update a.debts borrower (b.debts borrower)
    pledges := Function.update a.pledges borrower (b.pledges borrower) }

variable {ledger : Ledger} {c : Context} {price : U256} {s post : State}
  {borrower : Address} {seize repay minimum maximum paid shares : U256}

private theorem marked {ρ : Ty} {z : ρ.denote}
    {k : Parameters.Expr Ty.denote → Expr Ty.denote .u256 → Expr Ty.denote .u256 →
      Expr Ty.denote .u256 → Expr Ty.denote .u256 → Expr Ty.denote .u256 →
      Stmt Ty.denote Parameters ρ}
    (trust : Trusted ledger c price)
    (ok : (immutable (ι := Parameters) ρ fun p =>
      book.borrowAssets.load ρ fun debt => book.borrowShares.load ρ fun total =>
      book.debts[Expr.var (τ := .address) (V := Ty.denote) borrower].load ρ fun units =>
      book.pledges[Expr.var (τ := .address) (V := Ty.denote) borrower].load ρ fun pledge =>
      (IOracle.Handle.mk (Parameters.Expr.oracle p)).price (gas := .all) ρ fun quote =>
      val (Risk.owed units debt total) ρ fun liability =>
      Risk.check true pledge quote (Parameters.Expr.lltv p) liability ρ fun _ =>
      k p debt total units pledge quote).run c s = .ok (z, post)) :
    0 < price ∧ ¬Healthy (params c) price (read s) borrower ∧
      (k (.var ((Ty.of Parameters).decode c.immutables))
        (.var (read s).borrowAssets) (.var (read s).borrowShares)
        (.var ((read s).debts borrower)) (.var ((read s).pledges borrower))
        (.var price)).run c s = .ok (z, post) := by
  simp only [book, evm_simp] at ok
  simp at ok
  obtain ⟨o, ho, out, ⟨after, reply⟩, p, decoded, due, bill, test⟩ := ok
  have target : (params c).oracle = o :=
    Except.ok.inj (show (Except.ok (params c).oracle : Except Failure Address) = .ok o from ho)
  subst o
  obtain rfl := trust.feed s p ⟨out, after, reply, decoded⟩
  obtain ⟨pos, h, tail⟩ := Risk.check_ok (lltv := (params c).lltv) rfl test
  refine ⟨pos, ?_, tail⟩
  have e : due.toNat = Liability (read s) borrower := Risk.owed_ok bill
  unfold Healthy
  rw [← e]
  exact Nat.not_le.mpr (h.mp rfl)

private theorem positiveDebt {a : Accounts} (bad : ¬Healthy (params c) price a borrower) :
    0 < a.borrowAssets := by
  apply Decidable.byContradiction
  intro empty
  have zero : a.borrowAssets = 0 := by bv_omega
  apply bad
  simp [Healthy, Liability, zero, Risk.ceil]
  cases a.borrowShares.toNat <;> simp [Nat.div_eq_of_lt]

private theorem minus {a b x : U256} (le : b.toNat ≤ a.toNat) (h : a - b = x) :
    x.toNat + b.toNat = a.toNat := by
  rw [← h, BitVec.toNat_sub_of_le (BitVec.le_def.mpr le), Nat.sub_add_cancel le]

private theorem lossCap {loss last written rest final : U256}
    (lossEq : last.toNat + loss.toNat = rest.toNat)
    (due : written ≤ rest) (cleared : last = 0 ↔ final = 0)
    (precise : written < rest → last.toNat + written.toNat = rest.toNat)
    (round : last.toNat + written.toNat ≤ rest.toNat + 1) :
    loss.toNat = min written.toNat (rest.toNat - if final = 0 then 0 else 1) := by
  rw [Nat.min_def]
  by_cases small : written < rest
  · have eq := precise small
    split <;> split <;> bv_omega
  · split <;> split <;> bv_omega

theorem liquidated (trust : Trusted ledger c price)
    (ok : (contract.handler IMarket.liquidate.sig).run borrower seize repay minimum maximum c s =
      .ok ((paid, shares, ()), post)) :
    ∃ (a : Accounts) (x bonus loss lost : U256),
    Accrued c (read s) a ∧ 0 < price ∧ ¬Healthy (params c) price a borrower ∧
    bonus.toNat = Risk.incentiveFactor (params c).lltv.toNat ∧
    Risk.Auction seize repay price bonus a.borrowAssets a.borrowShares x shares ∧
    paid.toNat = Risk.ceil (shares.toNat * a.borrowAssets.toNat) a.borrowShares.toNat ∧
    minimum ≤ x ∧ paid ≤ maximum ∧
    x.toNat * price.toNat * 10 ^ 18 ≤ paid.toNat * bonus.toNat * 10 ^ 36 ∧
    Liquidated a (read post) borrower paid shares x loss lost ∧
    Balances ledger c s post [⟨.caller, (params c).loanToken, c.self, paid⟩,
      ⟨.contract, (params c).collateralToken, c.caller, x⟩] ∧
    post.logs.head? = some ⟨Event.Liquidate.decl,
      (c.caller, borrower, paid, shares, x, loss, lost, ())⟩ ∧
    post.get Lock.default.place = false := by
  obtain ⟨_, free, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IMarket.liquidate.sig.implement liquidate) (by decide)
    (args := (borrower, seize, repay, minimum, maximum, ())) (value := (paid, shares, ())) ok
  change (liquidate (.var borrower) (.var seize) (.var repay) (.var minimum) (.var maximum)).toStmt.run
    c _ = .ok ((paid, shares, ()), mid) at ran
  simp only [liquidate, Code.toStmt, bind] at ran
  obtain ⟨_, next⟩ := account_ok ran
  obtain ⟨t, interest, foreign, priced⟩ := accrue_ok next
  obtain ⟨pos, bad, pricing⟩ := marked trust priced
  obtain ⟨bonus, factor, sale⟩ := Risk.incentive_ok (lltv := (params c).lltv) rfl pricing
  obtain ⟨x, y, q, fill⟩ := Risk.auction_ok sale
  simp only [Shares.Amounts.Expr.assets, Shares.Amounts.Expr.shares, evm_simp, Values.get] at fill
  simp at fill
  obtain ⟨cost, charge, ⟨lo, hi⟩, col, ⟨fc, hc⟩, units, ⟨fu, hu⟩, live, ⟨fl, hl⟩, retire⟩ := fill
  obtain ⟨total, amount⟩ := Math.mulDivUp_ok (x := y) rfl rfl rfl charge
  have positive := positiveDebt bad
  have livePos : 0 < (read t).borrowShares.toNat := by bv_omega
  have bonusPos : 0 < bonus.toNat := by
    rw [factor]
    exact Nat.lt_of_lt_of_le (by decide) (Risk.incentive_bounds _).1
  have limit := q.reward_bound livePos (BitVec.lt_def.mp positive) bonusPos (paid := cost) amount
  obtain ⟨rest, _, empty, le, covered, round, _, cleanup⟩ :=
    Risk.remaining_ok (.inl positive) (paid := cost) rfl retire
  simp only [evm_simp] at cleanup
  simp at cleanup
  obtain ⟨lost, exhaust, written, bill, final, ⟨ff, hf⟩, remove⟩ := cleanup
  have writtenEq := Risk.owed_ok bill
  have finalUnits := minus ff hf
  have liveDebt : 0 < rest ∨ final = 0 := by bv_omega
  obtain ⟨last, due, cleared, _, _, gap, precise, commit⟩ :=
    Risk.remaining_ok liveDebt (paid := written) rfl remove
  simp only [book, collect, evm_simp] at commit
  simp at commit
  obtain ⟨loss, ⟨floss, hloss⟩, left, ⟨fleft, hleft⟩, supplied, ⟨fs, hs⟩, move⟩ := commit
  erw [pay_ok] at move
  simp only [Parameters.Expr.loanToken, Parameters.Expr.collateralToken, Values.get, evm_simp] at move
  simp at move
  obtain ⟨_, first, send⟩ := move
  erw [pay_ok] at send
  simp only [evm_simp, Values.get] at send
  simp at send
  obtain ⟨after, second, ret⟩ := send
  simp [Shares.Amounts.Expr.mk, evm_simp, Values.get] at ret
  obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := ret
  obtain ⟨st, _, _, _, money⟩ := Settlement.exchange first second trust.loan trust.collateral
    trust.settings.distinct
  refine ⟨_, x, bonus, loss, lost, interest, pos, bad, factor, q, amount, lo, hi, limit, ?_,
    money.frame foreign.symm rfl, rfl, free⟩
  erw [same st]
  have lossEq := (Nat.add_comm _ _).trans (minus floss hloss)
  have leftEq := minus fleft hleft
  have closed : lost = 0 ∨ col = 0 := exhaust.elim (fun h => .inr h.1) (fun h => .inl h.2.symm)
  have settled : col = 0 → left = 0 := by
    intro eq
    have e := (exhaust.resolve_right (fun h => h.1 eq)).2
    rw [← hleft, e, BitVec.sub_self]
    rfl
  have rule : loss.toNat = min (Risk.ceil (lost.toNat * (last.toNat + loss.toNat))
      (final.toNat + lost.toNat)) (last.toNat + loss.toNat - if final = 0 then 0 else 1) := by
    rw [lossEq, finalUnits, ← writtenEq]
    exact lossCap lossEq due cleared precise gap
  refine ⟨?_, ?_, ?_, ?_, ?_, cleared, ?_, ?_, ?_, minus fs hs, rule, ?_⟩
  · simp [read_eq, evm_simp]
    exact minus fc hc
  · simp [read_eq, evm_simp]
    exact closed
  · simp [read_eq, evm_simp]
    exact settled
  · simp [read_eq, evm_simp]
    exact (congrArg (· + y.toNat) leftEq).trans (minus fu hu)
  · exact (congrArg (· + y.toNat) finalUnits).trans (minus fl hl)
  · erw [lossEq]
    exact BitVec.le_def.mp le
  · erw [lossEq]
    exact covered
  · erw [lossEq]
    exact round
  · simp [read_eq, evm_simp]
    constructor <;> funext i <;> simp [Function.update]

end Omegyu.Std.Lending
