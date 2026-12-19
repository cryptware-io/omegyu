import Omegyu.Std.Finance.AMM.TradeLaw
import Omegyu.Std.Finance.AMM.LiquidityLaw
import Omegyu.Std.ERC.Token.Law

/-!
# Pool solvency across the entire installed interface

For valid curve immutables, faithful exact token transfers and an
outside caller, `initial` and `backed` cover both reserves. `traded`
proves preservation for each curve. `deterministic` rules out solver
discretion. The stable inequalities and their mutations live in
`Stable.Law`. Neither curve promises a market price or a stable peg.

Mutation record, 2026-12-14. Each group had a passing control.

* On the two-curve pool, accepting equal addresses or omitting validation
  broke `created`. Requiring both scales to be one broke `Curve.validate_iff`.
  Sizing with the opposite scale broke `size_ok`. Accepting a depth of
  one for product or using the input scale for both sides broke `quote_ok`.
  A fee change to 998 broke `product_ok`. The depth and fee replays used
  a larger recursion limit. A separate change to the certificate conjunction
  failed during pattern elaboration and is excluded.
* The price and conservation results build on the following settlement
  mutations from the original constant-product pool.

* Accepting identical assets broke `created`. Aliasing the reserve
  queries broke `observations` and `routes`. Unlocking the views also
  broke `refused`. Installing the wrong swap direction broke `routes`.
  Collecting from a caller-selected token failed the call policy on
  `contract`, which supplies the external-effects frame.
* Changing 997 to 998, changing 1000 to 997 or rounding up broke
  `product_ok` (then named `quote_ok`). The first two were isolated with a higher elaborator
  recursion limit so that the failures showed the actual price mismatch.
  A wrong payment recipient, a wrong input token, failing to debit the
  output reserve or checking the old reserve against the cap each
  broke `traded`. This is where both directions are connected to the
  price, product and backing proofs.
* Inverting the empty check or issuing one base unit instead of 10¹⁸
  broke `seeded`. Charging X twice, checking
  only the X cap or minting to the pool broke `provided`. Rounding down
  or using X for the Y limit broke `joined`. Rounding up, a wrong Y
  limit, a missing Y debit, burning from the pool or paying it instead
  of the caller broke `exited`. The per-share and full-exit laws use
  these exact settlement and supply postconditions.
* `backed` also depends on `shares_only` via `Token.ledger_only`.
  Injecting external transfers into the ERC-20 ledger operations broke
  the underlying frame proofs. See the ERC20 law index.
-/

namespace Omegyu.Std.AMM

open Settlement

theorem Added.backed {book c s post l x y} (change : Added book c s post l x y)
    (trust : Trusted book c) (prior : Backed book c s) : Backed book c post := by
  intro d
  have money := change.paid (asset c d) c.self
  have covered := prior d
  cases d <;> simp [asset, Payment.debit, Payment.credit, Payment.sender,
    trust.apart, trust.apart.symm, trust.outside.symm] at money covered ⊢
  · rw [change.reserveX, money]
    exact Nat.add_le_add_right covered _
  · rw [change.reserveY, money]
    exact Nat.add_le_add_right covered _

theorem Removed.backed {book c s post l x y} (change : Removed book c s post l x y)
    (trust : Trusted book c) (prior : Backed book c s) : Backed book c post := by
  intro d
  have money := change.paid (asset c d) c.self
  have covered := prior d
  have rx := change.reserveX
  have ry := change.reserveY
  cases d <;> simp [asset, Payment.debit, Payment.credit, Payment.sender,
    trust.apart, trust.apart.symm, trust.outside.symm] at money covered ⊢ <;> omega

/-- Even delegated LP transfers leave supply, reserves and external balances intact. -/
theorem shares_only {ι : Operand} (m : Method ι) (installed : m ∈ liquidity.methods)
    (args : Values m.params) (c : Context) (s post : State) (v : m.result.denote)
    (ok : (m.around Lock.all).call args c s = .ok (v, post)) :
    post.others = s.others ∧ supply post = supply s ∧ ∀ d, reserve post d = reserve s d := by
  by_cases view : m.mutability = .view
  · have read := (m.around Lock.all).view_state view ok
    rw [read]
    exact ⟨rfl, rfl, fun _ => rfl⟩
  obtain ⟨_, _, mid, ran, rfl⟩ := Lock.all_write Lock.default m view ok
  obtain ⟨unchangedAccounts, localOnly⟩ :=
    Token.module_ledger_only ⟨"Pool Share", "LP", 18⟩ m installed args c _ mid v ran
  have keeps :=
    Token.module_supply_constant ⟨"Pool Share", "LP", 18⟩ m installed args c _ mid v ran
  refine ⟨unchangedAccounts, keeps, ?_⟩
  intro d
  have unchanged := localOnly d.reserve.place
    (by cases d <;> simp [Place.Within, Token.ledger, ERC20.balancesAt, Side.reserve, evm_simp])
    (by cases d <;> simp [Place.Within, Token.ledger, ERC20.allowancesAt, Side.reserve, evm_simp])
  cases d <;> exact unchanged

/-- Compare the claim on each token per outstanding share by cross multiplication. -/
def Undiluted (s post : State) : Prop := ∀ d,
  (supply post).toNat * (reserve s d).toNat ≤ (supply s).toNat * (reserve post d).toNat

private theorem increase {s t x y n a : Nat} (supply : t = s + n) (balance : y = x + a)
    (pos : 0 < s) (cost : a = (n * x + (s - 1)) / s) : t * x ≤ s * y := by
  rw [supply, balance, Nat.add_mul, Nat.mul_add, Nat.mul_comm s a]
  exact Nat.add_le_add_left (rounded_up pos cost).1 _

private theorem decrease {s t x y n a : Nat} (supply : t + n = s) (balance : y + a = x)
    (paid : a = n * x / s) : t * x ≤ s * y := by
  have cost : s * a ≤ n * x := by rw [Nat.mul_comm, paid]; exact Nat.div_mul_le_self _ _
  have left := congrArg (· * x) supply
  have right := congrArg (s * ·) balance
  rw [Nat.add_mul] at left
  rw [Nat.mul_add] at right
  omega

theorem join_value {book : Ledger} (c : Context) (s post : State) (trust : Trusted book c)
    (l maxX maxY deadline : U256)
    (ok : (contract.handler IPool.joinPool.sig).run l maxX maxY deadline c s = .ok ((), post)) :
    Undiluted s post := by
  obtain ⟨_, pos, x, y, add, _, _, px, py⟩ := joined c s post trust l maxX maxY deadline ok
  intro d
  cases d
  · exact increase add.minted add.reserveX (BitVec.lt_def.mp pos) px
  · exact increase add.minted add.reserveY (BitVec.lt_def.mp pos) py

theorem exit_value {book : Ledger} (c : Context) (s post : State) (trust : Trusted book c)
    (l minX minY deadline : U256)
    (ok : (contract.handler IPool.exitPool.sig).run l minX minY deadline c s = .ok ((), post)) :
    Undiluted s post ∧ (l = supply s → supply post = 0 ∧ ∀ d, reserve post d = 0) := by
  obtain ⟨_, pos, x, y, sub, _, _, px, py⟩ := exited c s post trust l minX minY deadline ok
  constructor
  · intro d
    cases d
    · exact decrease sub.burned sub.reserveX px
    · exact decrease sub.burned sub.reserveY py
  · intro full
    have live : 0 < (supply s).toNat := BitVec.lt_def.mp pos
    rw [full, Nat.mul_div_cancel_left _ live] at px py
    have rx := sub.reserveX
    have ry := sub.reserveY
    have burnt := sub.burned
    rw [full] at burnt
    exact ⟨by bv_omega, fun d => by cases d <;> bv_omega⟩

/-- Every outstanding share has two nonempty reserves. An empty share
supply has no outstanding reserves. Both sides fit the arithmetic
bounds of their immutable curve. -/
def Balanced (c : Context) (s : State) : Prop :=
  ∀ d, Fits (pair c).curve d (reserve s d) ∧
    ((supply s).toNat = 0 ↔ (reserve s d).toNat = 0)

theorem Fits.smaller {p d} {x y : U256} (fit : Fits p d x) (le : y.toNat ≤ x.toNat) :
    Fits p d y :=
  ⟨BitVec.le_def.mpr (Nat.le_trans le (BitVec.le_def.mp fit.1)),
    fun live => Nat.le_trans (Nat.mul_le_mul_right _ le) (fit.2 live)⟩

theorem denominator_fits (x amount : Nat) (limit : x + amount ≤ cap.toNat) :
    x * 1000 + amount * 997 < 2 ^ 256 := by
  have bound : cap.toNat * 1000 < 2 ^ 256 := by decide +kernel
  refine Nat.lt_of_le_of_lt ?_ (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 1000 limit) bound)
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left amount (by decide +kernel)) _

theorem Added.balanced {book c s post l x y} (add : Added book c s post l x y)
    (pos : 0 < (supply s).toNat + l.toNat) : Balanced c post := by
  have hx := BitVec.lt_def.mp add.positive.1
  have hy := BitVec.lt_def.mp add.positive.2
  intro d
  rw [add.minted]
  cases d
  · refine ⟨add.limits.1, ?_⟩
    rw [add.reserveX]
    omega
  · refine ⟨add.limits.2, ?_⟩
    rw [add.reserveY]
    omega

theorem Removed.balanced {book c s post l x y} (sub : Removed book c s post l x y)
    (before : Balanced c s)
    (price : Undiluted s post ∧ (l = supply s → supply post = 0 ∧ ∀ d, reserve post d = 0)) :
    Balanced c post := by
  intro d
  obtain ⟨limit, empty⟩ := before d
  constructor
  · have smaller : (reserve post d).toNat ≤ (reserve s d).toNat := by
      cases d
      · have := sub.reserveX; omega
      · have := sub.reserveY; omega
    exact limit.smaller smaller
  · constructor
    · intro zero
      have burnt := sub.burned
      have all : l = supply s := BitVec.eq_of_toNat_eq (by omega)
      rw [(price.2 all).2 d]
      rfl
    · intro zero
      have value := price.1 d
      have burnt := sub.burned
      rw [zero, Nat.mul_zero] at value
      apply Classical.byContradiction
      intro live
      have occupied : (reserve s d).toNat ≠ 0 := mt empty.mpr (by omega)
      have := Nat.mul_pos (Nat.pos_of_ne_zero live) (Nat.pos_of_ne_zero occupied)
      omega

theorem Traded.balanced {book d c s post input minimum deadline depth amount out}
    (trade : Traded book d c s post input minimum deadline depth amount out) (prior : Balanced c s) :
    Balanced c post := by
  have pos := BitVec.lt_def.mp trade.liquid
  have got := BitVec.lt_def.mp trade.positive
  have spent := trade.removed
  have before := (prior d).2
  have supplyPos : (supply post).toNat ≠ 0 := by rw [trade.total]; omega
  intro side
  have either : side = d ∨ side = d.other := by cases side <;> cases d <;> simp [Side.other]
  rcases either with h | h <;> subst side
  · have increase := trade.added
    exact ⟨trade.bounded, by omega⟩
  · have live : 0 < (reserve post d.other).toNat := BitVec.lt_def.mp trade.remains
    exact ⟨(prior d.other).1.smaller (by omega), by omega⟩

theorem backed {book : Ledger} (c : Context) (trust : Trusted book c)
    (m : Method contract.immutables) (installed : m ∈ contract.entries) (args : Values m.params)
    (s post : State) (v : m.result.denote) (prior : Backed book c s)
    (ok : m.call args c s = .ok (v, post)) :
    Backed book c post ∧ (Balanced c s → Balanced c post) := by
  by_cases view : m.mutability = .view
  · rw [m.view_state view ok]
    exact ⟨prior, id⟩
  rw [routes.1] at installed
  obtain ⟨method, mem, rfl⟩ := List.mem_map.mp installed
  rcases List.mem_append.mp mem with pool | lp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at pool
    rcases pool with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl view
    · obtain ⟨x, y, deadline, _⟩ := args
      have add := (seeded c s post trust x y deadline ok).2.2
      exact ⟨add.backed trust prior, fun _ =>
        add.balanced (Nat.add_pos_right _ (by decide +kernel))⟩
    · obtain ⟨l, x, y, deadline, _⟩ := args
      obtain ⟨_, pos, _, _, change, _⟩ := joined c s post trust l x y deadline ok
      exact ⟨change.backed trust prior, fun _ =>
        change.balanced (Nat.add_pos_left (BitVec.lt_def.mp pos) _)⟩
    · obtain ⟨l, x, y, deadline, _⟩ := args
      obtain ⟨_, _, _, _, change, _⟩ := exited c s post trust l x y deadline ok
      exact ⟨change.backed trust prior, fun balanced =>
        change.balanced balanced (exit_value c s post trust l x y deadline ok)⟩
    · obtain ⟨input, minimum, deadline, ⟨depth, amount, _⟩, _⟩ := args
      have trade := traded .x c s post input minimum deadline depth amount v trust ok
      exact ⟨trade.backed trust prior, trade.balanced⟩
    · obtain ⟨input, minimum, deadline, ⟨depth, amount, _⟩, _⟩ := args
      have trade := traded .y c s post input minimum deadline depth amount v trust ok
      exact ⟨trade.backed trust prior, trade.balanced⟩
  · have localOnly := shares_only method lp args c s post v ok
    constructor
    · intro d
      rw [localOnly.2.2, localOnly.1]
      exact prior d
    · intro before d
      rw [localOnly.2.2, localOnly.2.1]
      exact before d

/-- Seed capital, LP supply and reserves all start at zero. -/
theorem initial (book : Ledger) (c : Context) (post : State) (p : Pair)
    (bound : (Ty.of Pair).denote)
    (ok : (Fn.apply contract.ctor (toVal p, ())).run c {} = .ok (bound, post)) :
    Backed book c post ∧ Balanced c post := by
  rw [(created c {} post p bound ok).2.2.2.2.2.2]
  have zero (d : Side) : reserve {} d = 0 := by cases d <;> rfl
  constructor
  · intro d
    rw [zero]
    exact Nat.zero_le _
  · intro d
    rw [zero]
    exact ⟨⟨by decide +kernel, fun _ => by simp⟩, Iff.rfl⟩

/-- A different solver cannot obtain a different price or manipulate
the depth with the same reserves, immutable parameters and input. -/
theorem deterministic {book d c s post post' input minimum deadline depth amount out
    minimum' deadline' depth' amount' out'}
    (a : Traded book d c s post input minimum deadline depth amount out)
    (b : Traded book d c s post' input minimum' deadline' depth' amount' out') :
    depth = depth' ∧ amount = amount' ∧ out = out' := by
  have l := a.priced
  have r := b.priced
  unfold Priced at l r
  split at l <;> rename_i h
  · rw [ite_eq_left h] at r
    exact ⟨l.1.trans r.1.symm, l.2.1.trans r.2.1.symm,
      BitVec.eq_of_toNat_eq (l.2.2.trans r.2.2.symm)⟩
  · rw [ite_eq_right h] at r
    obtain ⟨depthEq, outputEq⟩ := l.2.unique r.2
    have price := BitVec.eq_of_toNat_eq outputEq
    exact ⟨BitVec.eq_of_toNat_eq depthEq, l.1.symm.trans (price.trans r.1), price⟩

end Omegyu.Std.AMM
