import Omegyu.Std.ERC.Vault

/-!
# Resource laws for the vault with the standard fixed-supply token

An asset address is a parameter. The backing premise concerns actual
calls to that address, including the runtime, selector, gas and mode.
Each installed signature has a bound. Only a particular execution
determines the exact net charge.
-/

namespace Omegyu.Std.Vault

open Compile Evm.Gas

namespace Pricing

set_option maxHeartbeats 2000000 in
theorem inventory : ∀ m ∈ contract.methods,
    (Stmt.gather Demand.offers (Fn.blank m.body)).map (·.method) =
      (operation m.sig).methods := by decide +kernel

variable {asset : Address} {limits : List MethodLimit} (p : Pricing asset limits) {addr : Address}
    {t : Envelope} {b : Evm.Block} {w : Evm.World} {r : Receipt t}

def pool := p.vault.endpoint (asset, 24, ())

theorem complete : p.table.rows.map Prod.fst = contract.methods.map Method.sig :=
  p.table.complete

/-- Exact settlement after a run and the precomputed bound for every
installed method, including ERC-20 share methods and donations. -/
theorem resources (sig : Sig) (installed : sig ∈ contract.methods.map Method.sig)
    (code : w.CodeAt addr p.pool.code)
    (sent : t.to = some addr) (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact Calls.prague.oracle t b w = .ok r)
    (selected : (Resources.Route.method sig).Selects t.data)
    (backing : Dependency.Assumes (p.payments.bind sig) (Network.entry p.pool b w addr r)) :
    let price := (p.table.get sig installed).price
    r.gasUsed = max (Evm.Fork.prague.fees.floor t) (t.intrinsic .prague + r.own.gas + r.otherGas - r.refund) ∧
    r.own.gas ≤ price.own.localGas ∧ r.otherGas ≤ price.children.gas ∧
    price.bound.total.Covers r.events ∧ r.gasUsed ≤ max (Evm.Fork.prague.fees.floor t) (t.intrinsic .prague + price.bound.total.gas) :=
  p.table.settlement sig installed code sent ordinary billed selected backing

end Pricing
end Omegyu.Std.Vault
