import Omegyu.Std.Finance.Lending.AccrualLaw

/-! # Prices, slippage limits and token assumptions at a market -/

namespace Omegyu.Std.Lending

open Settlement

/-- A read through the immutable feed's typed zero-value view. -/
def Observed (c : Context) (s : State) (price : U256) : Prop :=
  ∃ words after, c.oracle.respond c.toEnv
    ⟨(params c).oracle, 0, .method IOracle.price.sig []⟩ s = .ok (words, after) ∧
    received IOracle.price.sig.result words = .ok price

/-- The feed supplies the correct price on every successful read in
this invocation. The oracle may fail and the market may refuse a zero.
An arbitrary external token need not satisfy these assumptions. -/
structure Trusted (ledger : Ledger) (c : Context) (price : U256) : Prop where
  settings : Admitted (params c)
  outside : c.caller ≠ c.self
  loan : Faithful ledger c (params c).loanToken
  collateral : Faithful ledger c (params c).collateralToken
  feed : ∀ (s : State) (x : U256), Observed c s x → x = price

def Liability (a : Accounts) (who : Address) : Nat :=
  Risk.ceil ((a.debts who).toNat * a.borrowAssets.toNat) a.borrowShares.toNat

def Healthy (p : Parameters) (price : U256) (a : Accounts) (who : Address) :=
  Liability a who ≤ Risk.capacity (a.pledges who).toNat price.toNat p.lltv.toNat

def Within (flow : Shares.Flow) (request limit x y : U256) : Prop :=
  match flow with
  | .pay => if request = 0 then x ≤ limit else limit ≤ y
  | .receive => if request = 0 then limit ≤ x else y ≤ limit

variable {ι : Operand} {ledger : Ledger} {c : Context} {price : U256} {s post : State}
  {ρ : Ty} {k : Unit → Stmt Ty.denote ι ρ} {z : ρ.denote}

theorem borrowTotals {ρ : Ty} {z : ρ.denote}
    {k : Expr Ty.denote .u256 → Expr Ty.denote .u256 → Stmt Ty.denote ι ρ}
    (h : (book.borrowAssets.load ρ fun a => book.borrowShares.load ρ (k a)).run c s =
      .ok (z, post)) :
    (k (.var (read s).borrowAssets) (.var (read s).borrowShares)).run c s =
      .ok (z, post) := by
  simp only [book, evm_simp] at h
  exact h

theorem account_ok {who : Address}
    (ok : (account (.var who) ρ k).run c s = .ok (z, post)) :
    ValidAccount c who ∧ (k ()).run c s = .ok (z, post) := by
  simp [account, evm_simp] at ok
  exact ok

theorem protect_ok {flow : Shares.Flow} {requested limit x y : U256}
    (ok : (protect flow (.var requested) (.var limit) (.var (x, y, ())) ρ k).run c s =
      .ok (z, post)) :
    Within flow requested limit x y ∧ (k ()).run c s = .ok (z, post) := by
  cases flow <;> simp [protect, Shares.Amounts.Expr.shares, Shares.Amounts.Expr.assets,
    evm_simp, Values.get, Within] at ok ⊢ <;> refine ⟨?_, ok.2⟩ <;>
    rcases ok.1 with ⟨h, v⟩ | ⟨h, v⟩
  all_goals
    split <;> rename_i cond <;> first
      | exact v
      | exact absurd cond h
      | exact absurd h cond

section
attribute [-evm_simp] received

theorem solvent_ok (trust : Trusted ledger c price) {who : Address}
    {k : Unit → Stmt Ty.denote Parameters ρ}
    (ok : (solvent (.var who) ρ k).run c s = .ok (z, post)) :
    Healthy (params c) price (read s) who ∧ (k ()).run c s = .ok (z, post) := by
  simp only [solvent, bind] at ok
  simp only [book, evm_simp] at ok
  simp at ok
  obtain ⟨a, b, step, cont⟩ := ok
  rw [or_comm] at step
  rcases step with ⟨zero, rfl⟩ | ⟨_, due, bill, o, ho, out, ⟨after, reply⟩, p, decoded, test⟩
  · have empty : (read s).debts who = 0 := zero
    refine ⟨?_, cont⟩
    simp [Healthy, Liability, empty, Risk.ceil]
    generalize (read s).borrowShares.toNat = n
    cases n <;> simp [Nat.div_eq_of_lt]
  · have target : (params c).oracle = o :=
      Except.ok.inj (show (Except.ok (params c).oracle : Except Failure Address) = .ok o from ho)
    subst o
    obtain rfl := trust.feed s p ⟨out, after, reply, decoded⟩
    obtain ⟨_, h, tail⟩ := Risk.check_ok (lltv := (params c).lltv) rfl test
    simp [evm_simp] at tail
    subst b
    refine ⟨?_, cont⟩
    simp at h
    have e : due.toNat = Liability (read s) who := Risk.owed_ok bill
    unfold Healthy
    rw [← e]
    exact h

end

end Omegyu.Std.Lending
