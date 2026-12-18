import Omegyu.Std.Finance.Lending.CoverageLaw
import Omegyu.Std.Finance.Lending.ValueLaw

/-!
# Lending market laws

* `created` checks all immutable inputs and the first accrual timestamp.
  `observations`, `currentRate`, `grant` and `authorize_ok` relate market
  views and operator authority to the stored positions and grants.
* `routes`, `surface_iff`, `frame` and `refused` cover the installed
  interface, including the call destinations and reentry lock.
* `accrued` and `accrue_ok` use the same pre-action utilization to
  compute the change on both sides. `Accrued.cash` and `Accrued.funded`
  show that interest preserves available cash and funding.

* `supplied`, `withdrawn`, `borrowed` and `repaid` give the asset and
  share exchange rates, slippage limits, changes in the aggregate
  and individual books and exact payments. `pledged` and `released`
  cover both directions of collateral custody. Borrowing and releasing
  collateral leave that owner healthy at the reported price.
* `liquidated` requires a strictly unhealthy account and bounds the
  seizure by the incentive on the actual payment. It accounts for
  every cancelled share and the write-off charged to suppliers.
* `initial` and `backed` establish conservation from fresh deployment
  across every installed route. Both share totals match all user
  balances. The contract holds all pledged collateral and unborrowed
  assets. This does not turn a risky loan into a guaranteed payment.
* `supply_value` and `withdrawal_value` protect the virtual exchange
  rate. `final_payment` shows the last debt shares can only be retired
  by share count at exactly the accrued loan balance.
* `Trusted` assumes admitted immutables, a caller outside the market,
  exact token transfers with the stated frame and a faithful feed.
  Each settlement law concerns successful calls. It does not guarantee
  timely oracle updates, liquidity, profitability or successful execution.

## Mutation record

With a passing control on 2026-12-14, allowing the same asset twice,
omitting curve validation, zeroing the initial timestamp or skipping
the oracle code check broke `created`. Omitting the view lock broke
`refused`. Reversing the operator and owner on read broke `routes`.
Swapping them on write broke `grant` and in the spending guard broke
`authorize_ok`. Collecting from a caller-selected token failed the call
policy on `contract`. Querying the caller's position instead
of the requested address broke `observations`. A constant zero rate
broke `currentRate`. Failing to credit interest to the supply
or inverting the elapsed time check broke `accrue_ok`. In an isolated
replay, using supply as the basis of the debt increase or crediting
borrowed principal as interest also broke `accrue_ok`. A separate
utilization operand swap hit the recursion limit and is excluded.

In isolated replays with the installed locked methods and passing controls,
inverting the payment limit or health test broke `protect_ok` or
`solvent_ok`. Crediting the caller broke `pledged` and `supplied`.
Sending collateral to the caller broke `released`. Ignoring outstanding
debt or burning asset units as shares broke `withdrawn`. Charging or
checking the receiver instead of the owner broke `borrowed`. Retiring
asset units as shares broke `repaid`. Writing off debt before exhausting
collateral, charging suppliers the payment or sending seized collateral
to the borrower broke `liquidated`. An additional change to the health
check at its liquidation call site timed out and is excluded. The
comparison mutations in `Risk.Law` cover both sides of the threshold.

The coverage and value results depend on those handler guarantees.
With a passing control over the locked implementation, crediting
supplier balances in assets while issuing shares broke `supplied`,
the conservation premise of `backed` and `supply_value`. Using assets
for share debits broke the corresponding premises of `withdrawal_value`
and `final_payment` above. Routing repayment to supply timed out in
the combined replay and is excluded.
-/
