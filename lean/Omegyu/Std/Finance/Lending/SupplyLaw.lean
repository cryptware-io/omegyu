import Omegyu.Std.Finance.Lending.MarketLaw

/-! # Supplier shares, withdrawals and liquidity -/

namespace Omegyu.Std.Lending

open Settlement

structure Issued (a b : Accounts) (beneficiary : Address) (x y : U256) : Prop where
  assets : b.supplyAssets.toNat = a.supplyAssets.toNat + x.toNat
  shares : b.supplyShares.toNat = a.supplyShares.toNat + y.toNat
  credit : (b.deposits beneficiary).toNat = (a.deposits beneficiary).toNat + y.toNat
  frame : b = { a with
    supplyAssets := b.supplyAssets
    supplyShares := b.supplyShares
    deposits := Function.update a.deposits beneficiary (b.deposits beneficiary) }

structure Redeemed (a b : Accounts) (owner : Address) (x y : U256) : Prop where
  assets : b.supplyAssets.toNat + x.toNat = a.supplyAssets.toNat
  shares : b.supplyShares.toNat + y.toNat = a.supplyShares.toNat
  debit : (b.deposits owner).toNat + y.toNat = (a.deposits owner).toNat
  liquid : b.borrowAssets ≤ b.supplyAssets
  frame : b = { a with
    supplyAssets := b.supplyAssets
    supplyShares := b.supplyShares
    deposits := Function.update a.deposits owner (b.deposits owner) }

variable {ι : Operand} {ledger : Ledger} {c : Context} {price : U256} {s post : State}
  {assets shares limit x y : U256} {beneficiary owner receiver : Address}

private theorem totals {ρ : Ty} {z : ρ.denote}
    {k : Expr Ty.denote .u256 → Expr Ty.denote .u256 → Stmt Ty.denote ι ρ}
    (h : (book.supplyAssets.load ρ fun a => book.supplyShares.load ρ (k a)).run c s =
      .ok (z, post)) :
    (k (.var (read s).supplyAssets) (.var (read s).supplyShares)).run c s =
      .ok (z, post) := by
  simp only [book, evm_simp] at h
  exact h

theorem supplied (trust : Trusted ledger c price)
    (ok : (contract.handler IMarket.supply.sig).run assets shares limit beneficiary c s =
      .ok ((x, y, ()), post)) :
    ValidAccount c beneficiary ∧ Within .pay assets limit x y ∧
    (∃ a, Accrued c (read s) a ∧
      Shares.Quoted standard .pay assets shares a.supplyAssets a.supplyShares x y ∧
      Issued a (read post) beneficiary x y) ∧
    Balances ledger c s post [⟨.caller, (params c).loanToken, c.self, x⟩] ∧
    post.logs.head? = some ⟨Event.Supply.decl, (c.caller, beneficiary, x, y, ())⟩ ∧
    post.get Lock.default.place = false := by
  obtain ⟨_, free, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IMarket.supply.sig.implement supply) (by decide)
    (args := (assets, shares, limit, beneficiary, ())) (value := (x, y, ())) ok
  change (supply (.var assets) (.var shares) (.var limit) (.var beneficiary)).toStmt.run
    c _ = .ok ((x, y, ()), mid) at ran
  simp only [supply, Code.toStmt, bind] at ran
  obtain ⟨valid, next⟩ := account_ok ran
  obtain ⟨t, interest, foreign, priced⟩ := accrue_ok next
  obtain ⟨a, b, q, checked⟩ := Shares.exchange_ok (totals priced)
  obtain ⟨slip, settled⟩ := protect_ok checked
  simp only [book, Shares.Amounts.Expr.assets, Shares.Amounts.Expr.shares, collect, evm_simp,
    Values.get] at settled
  simp at settled
  obtain ⟨_, ⟨fa, rfl⟩, _, ⟨fb, rfl⟩, _, _, ⟨fd, rfl⟩, move⟩ := settled
  erw [pay_ok] at move
  simp only [Parameters.Expr.loanToken, evm_simp, Values.get] at move
  simp at move
  obtain ⟨after, ack, ret⟩ := move
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ret
  obtain ⟨st, _, _, money⟩ := trust.loan.transfer _ _ _ rfl ack
  refine ⟨valid, slip, ⟨_, interest, q, ?_⟩, money.frame foreign.symm rfl, rfl, free⟩
  erw [same st]
  constructor
  · simp [read_eq, evm_simp, BitVec.toNat_add]
    exact fa
  · simp [read_eq, evm_simp, BitVec.toNat_add]
    exact fb
  · simp [read_eq, evm_simp, BitVec.toNat_add]
    exact fd
  · simp [read_eq, evm_simp]
    funext i
    simp [Function.update]

theorem withdrawn (trust : Trusted ledger c price)
    (ok : (contract.handler IMarket.withdraw.sig).run assets shares limit owner receiver c s =
      .ok ((x, y, ()), post)) :
    Authorized c (read s) owner receiver ∧ Within .receive assets limit x y ∧
    (∃ a, Accrued c (read s) a ∧
      Shares.Quoted standard .receive assets shares a.supplyAssets a.supplyShares x y ∧
      Redeemed a (read post) owner x y) ∧
    Balances ledger c s post [⟨.contract, (params c).loanToken, receiver, x⟩] ∧
    post.logs.head? = some ⟨Event.Withdraw.decl, (c.caller, owner, receiver, x, y, ())⟩ ∧
    post.get Lock.default.place = false := by
  obtain ⟨_, free, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IMarket.withdraw.sig.implement withdraw) (by decide)
    (args := (assets, shares, limit, owner, receiver, ())) (value := (x, y, ())) ok
  change (withdraw (.var assets) (.var shares) (.var limit) (.var owner) (.var receiver)).toStmt.run
    c _ = .ok ((x, y, ()), mid) at ran
  simp only [withdraw, Code.toStmt, bind] at ran
  obtain ⟨auth, next⟩ := authorize_ok ran
  obtain ⟨t, interest, foreign, priced⟩ := accrue_ok next
  obtain ⟨a, b, q, checked⟩ := Shares.exchange_ok (totals priced)
  obtain ⟨slip, settled⟩ := protect_ok checked
  simp only [book, Shares.Amounts.Expr.assets, Shares.Amounts.Expr.shares, available, evm_simp,
    Values.get] at settled
  simp at settled
  obtain ⟨_, ⟨fa, rfl⟩, liquid, _, ⟨fd, rfl⟩, _, ⟨fb, rfl⟩, move⟩ := settled
  erw [pay_ok] at move
  simp only [Parameters.Expr.loanToken, evm_simp, Values.get] at move
  simp at move
  obtain ⟨after, ack, ret⟩ := move
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ret
  obtain ⟨st, _, _, money⟩ := trust.loan.transfer _ _ _ rfl ack
  refine ⟨auth, slip, ⟨_, interest, q, ?_⟩, money.frame foreign.symm rfl, rfl, free⟩
  erw [same st]
  constructor
  · simp [read_eq, evm_simp, -BitVec.toNat_sub]
    erw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr fa), Nat.sub_add_cancel fa]
    rfl
  · simp [read_eq, evm_simp, -BitVec.toNat_sub]
    erw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr fb), Nat.sub_add_cancel fb]
    rfl
  · simp [read_eq, evm_simp, -BitVec.toNat_sub]
    erw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr fd), Nat.sub_add_cancel fd]
  · exact liquid
  · simp [read_eq, evm_simp]
    funext i
    simp [Function.update]

end Omegyu.Std.Lending
