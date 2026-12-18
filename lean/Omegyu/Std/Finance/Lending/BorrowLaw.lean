import Omegyu.Std.Finance.Lending.MarketLaw

/-! # Debt issuance and retirement -/

namespace Omegyu.Std.Lending

open Settlement

structure Borrowed (a b : Accounts) (owner : Address) (x y : U256) : Prop where
  assets : b.borrowAssets.toNat = a.borrowAssets.toNat + x.toNat
  shares : b.borrowShares.toNat = a.borrowShares.toNat + y.toNat
  debt : (b.debts owner).toNat = (a.debts owner).toNat + y.toNat
  liquid : b.borrowAssets ≤ b.supplyAssets
  frame : b = { a with
    borrowAssets := b.borrowAssets
    borrowShares := b.borrowShares
    debts := Function.update a.debts owner (b.debts owner) }

structure Repaid (a b : Accounts) (borrower : Address) (x y : U256) : Prop where
  assets : b.borrowAssets ≤ a.borrowAssets
  paid : a.borrowAssets.toNat ≤ b.borrowAssets.toNat + x.toNat
  rounding : b.borrowAssets.toNat + x.toNat ≤ a.borrowAssets.toNat + 1
  exact : x < a.borrowAssets → b.borrowAssets.toNat + x.toNat = a.borrowAssets.toNat
  empty : b.borrowAssets = 0 ↔ b.borrowShares = 0
  shares : b.borrowShares.toNat + y.toNat = a.borrowShares.toNat
  debt : (b.debts borrower).toNat + y.toNat = (a.debts borrower).toNat
  frame : b = { a with
    borrowAssets := b.borrowAssets
    borrowShares := b.borrowShares
    debts := Function.update a.debts borrower (b.debts borrower) }

variable {ledger : Ledger} {c : Context} {price : U256} {s post : State}
  {assets shares limit x y : U256} {borrower owner receiver : Address}

theorem borrowed (trust : Trusted ledger c price)
    (ok : (contract.handler IMarket.borrow.sig).run assets shares limit owner receiver c s =
      .ok ((x, y, ()), post)) :
    Authorized c (read s) owner receiver ∧ Within .receive assets limit x y ∧
    (∃ a, Accrued c (read s) a ∧ (a.borrowAssets = 0 ↔ a.borrowShares = 0) ∧
      Shares.Filled .receive assets shares
        (if a.borrowShares = 0 then standard.assets else a.borrowAssets)
        (if a.borrowShares = 0 then standard.shares else a.borrowShares) x y ∧
      Borrowed a (read post) owner x y) ∧
    Healthy (params c) price (read post) owner ∧
    Balances ledger c s post [⟨.contract, (params c).loanToken, receiver, x⟩] ∧
    post.logs.head? = some ⟨Event.Borrow.decl, (c.caller, owner, receiver, x, y, ())⟩ ∧
    post.get Lock.default.place = false := by
  obtain ⟨_, free, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IMarket.borrow.sig.implement borrow) (by decide)
    (args := (assets, shares, limit, owner, receiver, ())) (value := (x, y, ())) ok
  change (borrow (.var assets) (.var shares) (.var limit) (.var owner) (.var receiver)).toStmt.run
    c _ = .ok ((x, y, ()), mid) at ran
  simp only [borrow, Code.toStmt, bind] at ran
  obtain ⟨auth, next⟩ := authorize_ok ran
  obtain ⟨t, interest, foreign, priced⟩ := accrue_ok next
  obtain ⟨empty, a, b, q, checked⟩ := Shares.debt_ok (borrowTotals priced)
  obtain ⟨slip, settled⟩ := protect_ok checked
  simp only [book, Shares.Amounts.Expr.assets, Shares.Amounts.Expr.shares, available, evm_simp,
    Values.get] at settled
  simp at settled
  obtain ⟨_, ⟨fa, rfl⟩, liquid, _, ⟨fb, rfl⟩, _, ⟨fd, rfl⟩, solv⟩ := settled
  obtain ⟨safe, move⟩ := solvent_ok trust solv
  simp only [evm_simp] at move
  erw [pay_ok] at move
  simp only [Parameters.Expr.loanToken, evm_simp, Values.get] at move
  simp at move
  obtain ⟨after, ack, ret⟩ := move
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ret
  obtain ⟨st, _, _, money⟩ := trust.loan.transfer _ _ _ rfl ack
  refine ⟨auth, slip, ⟨_, interest, empty, q, ?_⟩, ?_, money.frame foreign.symm rfl, rfl, free⟩
  all_goals erw [same st]
  · constructor
    · simp [read_eq, evm_simp, BitVec.toNat_add]
      exact fa
    · simp [read_eq, evm_simp, BitVec.toNat_add]
      exact fb
    · simp [read_eq, evm_simp, BitVec.toNat_add]
      exact fd
    · exact liquid
    · simp [read_eq, evm_simp]
      funext i
      simp [Function.update]
  · exact safe

theorem repaid (trust : Trusted ledger c price)
    (ok : (contract.handler IMarket.repay.sig).run assets shares limit borrower c s =
      .ok ((x, y, ()), post)) :
    ValidAccount c borrower ∧ Within .pay assets limit x y ∧
    (∃ a, Accrued c (read s) a ∧ 0 < a.borrowAssets ∧ 0 < a.borrowShares ∧
      Shares.Filled .pay assets shares a.borrowAssets a.borrowShares x y ∧
      Repaid a (read post) borrower x y) ∧
    Balances ledger c s post [⟨.caller, (params c).loanToken, c.self, x⟩] ∧
    post.logs.head? = some ⟨Event.Repay.decl, (c.caller, borrower, x, y, ())⟩ ∧
    post.get Lock.default.place = false := by
  obtain ⟨_, free, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IMarket.repay.sig.implement repay) (by decide)
    (args := (assets, shares, limit, borrower, ())) (value := (x, y, ())) ok
  change (repay (.var assets) (.var shares) (.var limit) (.var borrower)).toStmt.run
    c _ = .ok ((x, y, ()), mid) at ran
  simp only [repay, Code.toStmt, bind] at ran
  obtain ⟨valid, next⟩ := account_ok ran
  obtain ⟨t, interest, foreign, priced⟩ := accrue_ok next
  obtain ⟨empty, a, b, q, checked⟩ := Shares.debt_ok (borrowTotals priced)
  obtain ⟨slip, settled⟩ := protect_ok checked
  simp only [book, Shares.Amounts.Expr.assets, Shares.Amounts.Expr.shares, collect, evm_simp,
    Values.get] at settled
  simp at settled
  obtain ⟨_, ⟨fb, rfl⟩, retire⟩ := settled
  have live : 0 < (read t).borrowShares :=
    BitVec.lt_def.mpr (Nat.lt_of_lt_of_le (BitVec.lt_def.mp q.shares) fb)
  have debt : 0 < (read t).borrowAssets := by bv_omega
  have issued : (read t).borrowShares ≠ 0 := by bv_omega
  rw [ite_eq_right issued, ite_eq_right issued] at q
  obtain ⟨left, _, zero, le, paid, rounded, eq, rest⟩ :=
    Risk.remaining_ok (Or.inl debt) (paid := a) rfl retire
  simp only [evm_simp] at rest
  simp at rest
  obtain ⟨_, ⟨fd, rfl⟩, move⟩ := rest
  erw [pay_ok] at move
  simp only [Parameters.Expr.loanToken, evm_simp, Values.get] at move
  simp at move
  obtain ⟨after, ack, ret⟩ := move
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ret
  obtain ⟨st, _, _, money⟩ := trust.loan.transfer _ _ _ rfl ack
  refine ⟨valid, slip, ⟨_, interest, debt, live, q, ?_⟩, money.frame foreign.symm rfl, rfl, free⟩
  erw [same st]
  refine ⟨le, paid, rounded, eq, zero, ?_, ?_, ?_⟩
  · simp [read_eq, evm_simp, -BitVec.toNat_sub]
    erw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr fb), Nat.sub_add_cancel fb]
    rfl
  · simp [read_eq, evm_simp, -BitVec.toNat_sub]
    erw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr fd), Nat.sub_add_cancel fd]
  · simp [read_eq, evm_simp]
    funext i
    simp [Function.update]

end Omegyu.Std.Lending
