import Omegyu.Std.Finance.Lending.SupplyLaw
import Omegyu.Std.Finance.Lending.BorrowLaw
import Omegyu.Std.Finance.Lending.CollateralLaw
import Omegyu.Std.Finance.Lending.LiquidationLaw
import Omegyu.Std.Finance.Settlement.Total

/-! # Matching the market books to custody -/

namespace Omegyu.Std.Lending

open Settlement

/-- Loans fit within supply. Idle assets and pledged collateral are
actually held. Every share in either aggregate belongs to an account. -/
structure Covered (a : Accounts) (cash security : Nat) : Prop where
  liquid : a.borrowAssets.toNat ≤ a.supplyAssets.toNat
  cashHeld : a.supplyAssets.toNat ≤ cash + a.borrowAssets.toNat
  deposits : Total a.deposits a.supplyShares.toNat
  debts : Total a.debts a.borrowShares.toNat
  live : a.borrowAssets = 0 ↔ a.borrowShares = 0
  collateral : ∃ n, Total a.pledges n ∧ n ≤ security

def held (ledger : Ledger) (c : Context) (s : State) (token : Address) :=
  ledger token (s.others token) c.self

def Backed (ledger : Ledger) (c : Context) (s : State) :=
  Covered (read s) (held ledger c s (params c).loanToken)
    (held ledger c s (params c).collateralToken)

variable {a b : Accounts} {cash security next : Nat} {who : Address} {x y : U256}
  {ledger : Ledger} {c : Context} {s post : State} {price : U256}

theorem Covered.accrue (h : Covered a cash security) (step : Accrued c a b) :
    Covered b cash security := by
  refine ⟨BitVec.le_def.mp (step.funded (BitVec.le_def.mpr h.liquid)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [step.supplied, step.borrowed, ← Nat.add_assoc]
    exact Nat.add_le_add_right h.cashHeld _
  · rw [step.rest]
    exact h.deposits
  · rw [step.rest]
    exact h.debts
  · have before := h.live
    have value := step.borrowed
    have units : b.borrowShares = a.borrowShares := by rw [step.rest]
    rw [units, ← before]
    constructor
    · intro eq
      rw [eq] at value
      exact BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq value.symm)))
    · intro eq
      simp [eq, income, Interest.amount] at value
      exact BitVec.eq_of_toNat_eq value
  · rw [step.rest]
    exact h.collateral

theorem Covered.issue (h : Covered a cash security) (step : Issued a b who x y)
    (inflow : next = cash + x.toNat) : Covered b next security := by
  have A := step.assets
  have S := step.shares
  have P := step.credit
  have L := h.liquid
  have C := h.cashHeld
  rw [step.frame]
  exact ⟨by dsimp; omega, by dsimp; omega, h.deposits.update (by dsimp; omega),
    h.debts, h.live, h.collateral⟩

theorem Covered.redeem (h : Covered a cash security) (step : Redeemed a b who x y)
    (outflow : next + x.toNat = cash) : Covered b next security := by
  have A := step.assets
  have S := step.shares
  have P := step.debit
  have C := h.cashHeld
  have liquid := BitVec.le_def.mp step.liquid
  rw [step.frame] at liquid ⊢
  exact ⟨liquid, by dsimp; omega, h.deposits.update (by dsimp; omega),
    h.debts, h.live, h.collateral⟩

theorem Covered.draw (h : Covered a cash security) (step : Borrowed a b who x y)
    (assets : 0 < x) (shares : 0 < y) (outflow : next + x.toNat = cash) :
    Covered b next security := by
  have A := step.assets
  have S := step.shares
  have P := step.debt
  have C := h.cashHeld
  have liquid := BitVec.le_def.mp step.liquid
  rw [step.frame] at liquid ⊢
  exact ⟨liquid, by dsimp; omega, h.deposits, h.debts.update (by dsimp; omega),
    by dsimp; bv_omega, h.collateral⟩

theorem Covered.repay (h : Covered a cash security) (step : Repaid a b who x y)
    (inflow : next = cash + x.toNat) : Covered b next security := by
  have A := step.paid
  have S := step.shares
  have P := step.debt
  have C := h.cashHeld
  have liquid := Nat.le_trans (BitVec.le_def.mp step.assets) h.liquid
  rw [step.frame]
  exact ⟨liquid, by dsimp; omega, h.deposits, h.debts.update (by dsimp; omega),
    step.empty, h.collateral⟩

theorem Covered.pledge (h : Covered a cash security)
    (credit : (b.pledges who).toNat = (a.pledges who).toNat + x.toNat)
    (frame : b = { a with pledges := Function.update a.pledges who (b.pledges who) })
    (inflow : next = security + x.toNat) : Covered b cash next := by
  obtain ⟨n, total, limit⟩ := h.collateral
  rw [frame]
  exact ⟨h.liquid, h.cashHeld, h.deposits, h.debts, h.live,
    n + x.toNat, total.update (by omega), by omega⟩

theorem Covered.release (h : Covered a cash security)
    (debit : (b.pledges who).toNat + x.toNat = (a.pledges who).toNat)
    (frame : b = { a with pledges := Function.update a.pledges who (b.pledges who) })
    (outflow : next + x.toNat = security) : Covered b cash next := by
  obtain ⟨n, total, limit⟩ := h.collateral
  have fit := total.bound who
  rw [frame]
  exact ⟨h.liquid, h.cashHeld, h.deposits, h.debts, h.live,
    n - x.toNat, total.update (by omega), by omega⟩

theorem Covered.liquidate {loss lost seized : U256} {rest : Nat}
    (h : Covered a cash security) (step : Liquidated a b who x y seized loss lost)
    (inflow : next = cash + x.toNat) (outflow : rest + seized.toNat = security) :
    Covered b next rest := by
  obtain ⟨n, total, limit⟩ := h.collateral
  have fit := total.bound who
  have pledge := step.pledge
  have A := step.loan
  have D := step.covered
  have S := step.sharesOut
  have U := step.units
  have W := step.writeOff
  have C := h.cashHeld
  have L := h.liquid
  rw [step.frame]
  exact ⟨by dsimp; omega, by dsimp; omega, h.deposits, h.debts.update (by dsimp; omega),
    step.empty, n - seized.toNat, total.update (by omega), by omega⟩

/-- A freshly created market has no outstanding claims. -/
theorem initial (p : Parameters) (bound : (Ty.of Parameters).denote)
    (ok : (Fn.apply contract.ctor (toVal p, ())).run c {} = .ok (bound, post)) :
    Backed ledger c post := by
  obtain ⟨_, _, state, _⟩ := created _ _ _ _ _ ok
  unfold Backed
  rw [state]
  exact ⟨Nat.le_refl 0, Nat.zero_le _, Total.zero (fun _ => rfl), Total.zero (fun _ => rfl),
    Iff.rfl, 0, Total.zero (fun _ => rfl), Nat.zero_le _⟩

set_option maxRecDepth 4096 in
/-- Inductive preservation over every entry in the locked dispatch table. -/
theorem backed (trust : Trusted ledger c price)
    (m : Method contract.immutables) (installed : m ∈ contract.entries) (args : Values m.params)
    (v : m.result.denote) (prior : Backed ledger c s)
    (ok : m.call args c s = .ok (v, post)) : Backed ledger c post := by
  by_cases view : m.mutability = .view
  · rw [m.view_state view ok]
    exact prior
  rw [← Method.run_eq] at ok
  have apart := trust.settings.distinct
  have out := trust.outside.symm
  unfold Backed held at prior ⊢
  rw [routes.1] at installed
  obtain ⟨method, mem, rfl⟩ := List.mem_map.mp installed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl view
  · obtain ⟨d, on, _⟩ := args
    obtain ⟨_, _, frame, quiet, _⟩ := grant c s post d on ok
    rw [frame, quiet]
    exact ⟨prior.liquid, prior.cashHeld, prior.deposits, prior.debts, prior.live, prior.collateral⟩
  · obtain ⟨step, quiet, _⟩ := accrued ok
    rw [quiet]
    exact prior.accrue step
  · obtain ⟨a, b, l, who, _⟩ := args
    obtain ⟨x, y, _⟩ := v
    obtain ⟨_, _, ⟨_, step, _, effect⟩, money, _⟩ := supplied trust ok
    have cash := money (params c).loanToken c.self
    have col := money (params c).collateralToken c.self
    simp [Payment.debit, Payment.credit, Payment.sender, apart.symm, out] at cash col
    rw [col]
    exact (prior.accrue step).issue effect cash
  · obtain ⟨a, b, l, who, to, _⟩ := args
    obtain ⟨x, y, _⟩ := v
    obtain ⟨auth, _, ⟨_, step, _, effect⟩, money, _⟩ := withdrawn trust ok
    have receiver := auth.2.1.2.symm
    have cash := money (params c).loanToken c.self
    have col := money (params c).collateralToken c.self
    simp [Payment.debit, Payment.credit, Payment.sender, apart.symm, receiver] at cash col
    rw [col]
    exact (prior.accrue step).redeem effect cash
  · obtain ⟨a, b, l, who, to, _⟩ := args
    obtain ⟨x, y, _⟩ := v
    obtain ⟨auth, _, ⟨_, step, _, q, effect⟩, _, money, _⟩ := borrowed trust ok
    have receiver := auth.2.1.2.symm
    have cash := money (params c).loanToken c.self
    have col := money (params c).collateralToken c.self
    simp [Payment.debit, Payment.credit, Payment.sender, apart.symm, receiver] at cash col
    rw [col]
    exact (prior.accrue step).draw effect q.assets q.shares cash
  · obtain ⟨a, b, l, who, _⟩ := args
    obtain ⟨x, y, _⟩ := v
    obtain ⟨_, _, ⟨_, step, _, _, _, effect⟩, money, _⟩ := repaid trust ok
    have cash := money (params c).loanToken c.self
    have col := money (params c).collateralToken c.self
    simp [Payment.debit, Payment.credit, Payment.sender, apart.symm, out] at cash col
    rw [col]
    exact (prior.accrue step).repay effect cash
  · obtain ⟨a, who, _⟩ := args
    obtain ⟨_, _, credit, frame, money, _⟩ := pledged trust ok
    have cash := money (params c).loanToken c.self
    have col := money (params c).collateralToken c.self
    simp [Payment.debit, Payment.credit, Payment.sender, apart, out] at cash col
    rw [cash]
    exact prior.pledge credit frame col
  · obtain ⟨a, who, to, _⟩ := args
    obtain ⟨auth, _, ⟨_, step, debit, frame⟩, _, money, _⟩ := released trust ok
    have receiver := auth.2.1.2.symm
    have cash := money (params c).loanToken c.self
    have col := money (params c).collateralToken c.self
    simp [Payment.debit, Payment.credit, Payment.sender, apart, receiver] at cash col
    rw [cash]
    exact (prior.accrue step).release debit frame col
  · obtain ⟨who, a, b, lo, hi, _⟩ := args
    obtain ⟨x, y, _⟩ := v
    obtain ⟨_, _, _, _, _, step, _, _, _, _, _, _, _, _, effect, money, _⟩ := liquidated trust ok
    have cash := money (params c).loanToken c.self
    have col := money (params c).collateralToken c.self
    simp [Payment.debit, Payment.credit, Payment.sender, apart, apart.symm, out] at cash col
    exact (prior.accrue step).liquidate effect cash col

end Omegyu.Std.Lending
