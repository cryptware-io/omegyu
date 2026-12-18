import Omegyu.Compile.Law.Sound.Linked

/-!
# Pricing every method in a deployment

Enumerate the installed signatures once. An unresolved method prevents
the table from being issued. Lookups consume membership in the contract's
own inventory and return the corresponding proof-carrying price.
-/

namespace Omegyu.Compile

open Evm.Gas

variable {calls : Calls}

structure MethodTable (e : Endpoint calls) (resolve : Sig → Option (Dependency calls)) where
  get : ∀ sig ∈ e.contract.methods.map Method.sig, MethodCost e sig (resolve sig)

namespace Endpoint

variable (e : Endpoint calls) (resolve : Sig → Option (Dependency calls))

private def collect : (sigs : List Sig) →
    Except String (∀ sig ∈ sigs, MethodCost e sig (resolve sig))
  | [] => .ok fun _ member => False.elim (List.not_mem_nil member)
  | head :: tail => do
    let price ← e.methodCost head (resolve head)
    let rest ← collect tail
    return fun sig member =>
      if same : sig = head then same.symm ▸ price
      else rest sig ((List.mem_cons.mp member).resolve_left same)

def methodTable : Except String (MethodTable e resolve) := do
  return ⟨← e.collect resolve (e.contract.methods.map Method.sig)⟩

end Endpoint

namespace MethodTable

variable {e : Endpoint calls} {resolve : Sig → Option (Dependency calls)}
    (table : MethodTable e resolve) {addr : Address} {w : Evm.World} {t : Envelope}
    {b : Evm.Block} {r : Receipt t}

def rows : List (Sig × FrameCost) :=
  (e.contract.methods.map Method.sig).attach.map fun s => (s.val, (table.get s.val s.property).price)

theorem complete : table.rows.map Prod.fst = e.contract.methods.map Method.sig := by
  rw [rows, List.map_map]
  exact List.attach_map_subtype_val _

/-- Exact net charge for this execution, with independent bounds on
the caller, all children, and the highest peaks across their frames. -/
theorem settlement (sig : Sig) (installed : sig ∈ e.contract.methods.map Method.sig)
    (code : w.CodeAt addr e.code)
    (sent : t.to = some addr) (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact calls.oracle t b w = .ok r)
    (selected : (Resources.Route.method sig).Selects t.data)
    (linked : Dependency.Assumes (resolve sig) (Network.entry e b w addr r)) :
    let price := (table.get sig installed).price
    r.gasUsed = max (Evm.Fork.prague.fees.floor t) (t.intrinsic .prague + r.own.gas + r.otherGas - r.refund) ∧
    r.own.gas ≤ price.own.localGas ∧ r.otherGas ≤ price.children.gas ∧
    price.bound.total.Covers r.events ∧ r.gasUsed ≤ max (Evm.Fork.prague.fees.floor t) (t.intrinsic .prague + price.bound.total.gas) := by
  have measure := (table.get sig installed).measure code sent ordinary billed selected linked
  have debit := measure.own.debit
  simp only [Nat.zero_max, show Memory.price 0 = 0 from rfl, Nat.add_zero] at debit
  have exactBill := r.settlement
  exact ⟨exactBill, Nat.le_trans (Nat.le_add_right _ _) debit, measure.children.1,
    measure.total, (MethodCost.receipt measure).2.2⟩

end MethodTable
end Omegyu.Compile
