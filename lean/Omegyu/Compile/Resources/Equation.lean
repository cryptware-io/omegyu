import Omegyu.Compile.Resources.Build

/-!
# Gas equations for compiled contracts

A transaction has a price even when a bytecode analysis runs out of fuel.
Separate the terms that require a world from the bounds that callers can
compute before execution. Keep the source of each ceiling visible.

The control passed. Adding one to the measured root charge broke `Build.exact`.
Removing child gas broke `Charges.exact`. Raising
the lower bound by one broke `gasFloor_le`. Pinning zero instead of
the input broke `pin_selects`. Omitting the data floor or cutting the
fallback grant by one broke `bounded_forecast`. Requiring a build error
for a successful compilation broke `gas_equation`.
-/

namespace Omegyu

open Evm.Gas

namespace Resources

/-- Gross charges outside the root include code deposit on creation.
Credit is the refundable amount before applying the transaction cap. -/
structure Charges where
  root : Nat
  children : Nat
  credit : Nat
  deriving Repr, DecidableEq

def Charges.ofReceipt {t : Envelope} (r : Receipt t) : Charges :=
  ⟨r.own.gas, r.otherGas,
    ((r.authorizationRefund : Int) + (r.answer.result.journal {}).refund).toNat⟩

/-- The Prague fee equation. The data floor applies after the capped refund. -/
def Charges.gas (t : Envelope) (x : Charges) : Nat :=
  let gross := t.intrinsic + x.root + x.children
  let fees := Evm.Fork.prague.fees
  max (fees.floor t) (gross - min (gross / fees.refundQuotient) x.credit)

theorem Charges.exact {t : Envelope} (r : Receipt t) : (ofReceipt r).gas t = r.gasUsed := by
  unfold gas ofReceipt Receipt.gasUsed Receipt.refund
  rw [r.gross_split]

/-- Even a full refund credit cannot offset more than the allowed fraction
of intrinsic gas. The data floor can give a stronger lower bound. -/
def gasFloor (t : Envelope) : Nat :=
  let fees := Evm.Fork.prague.fees
  max (fees.floor t) (t.intrinsic - t.intrinsic / fees.refundQuotient)

theorem gasFloor_le {t : Envelope} (r : Receipt t) : gasFloor t ≤ r.gasUsed := by
  refine Nat.max_le.mpr ⟨Nat.le_max_left _ _, ?_⟩
  have discount : 4 * r.gross ≤ 5 * r.gasUsed := r.cost_bounds.2.1
  have base : t.intrinsic ≤ r.gross := Nat.le_add_right ..
  change t.intrinsic - t.intrinsic / 5 ≤ r.gasUsed
  omega

/-- A protocol limit bounds spending. Only an inspected estimate can
also witness sufficient funding for this frame. -/
inductive Forecast where
  | inspected (estimate : Estimate)
  | metered
  deriving Repr, DecidableEq

def Forecast.budget (f : Forecast) (grant : Nat) : Budget :=
  match f with
  | .inspected a => a.budget
  | .metered => .protocol grant

/-- For an open estimate, supply the gas actually charged outside the
root or an upper bound on it. A closed estimate ignores this argument. -/
def Forecast.ceiling (f : Forecast) (t : Envelope) (other : Nat) : Nat :=
  min t.gas (max (Evm.Fork.prague.fees.floor t)
    (t.intrinsic + (f.budget t.budget).gas.eval other))

private def pin (data : ByteArray) (r : Route) (i : Nat) : Route :=
  let offset := BitVec.ofNat 256 (4 + 32 * i)
  r.wordEq offset (Stack.load data offset)

private theorem pin_selects {data : ByteArray} {r : Route} (h : r.Selects data)
    (indices : List Nat) : (indices.foldl (pin data) r).Selects data := by
  induction indices generalizing r with
  | nil => exact h
  | cons i is ih => exact ih (Route.wordEq_iff.mpr ⟨h, rfl⟩)

/-- Specialize the route to actual ABI words, including lengths, counts
and offsets. Stopping early leaves the other words unconstrained. -/
def specialize (c : Contract) (data : ByteArray) (fuel : Nat) : Route :=
  (List.range (min fuel (Evm.Gas.words (data.size - 4)))).foldl (pin data) (classify c data)

theorem specialize_selects (c : Contract) {data : ByteArray} (fits : data.size < 2^256)
    (fuel : Nat) : (specialize c data fuel).Selects data :=
  pin_selects (classify_selects c fits) _

end Resources

namespace Compile

open Resources

variable {c : Contract} {calls : Calls} {fuel : Nat} {share : Bool}

namespace Build

variable (q : Build c calls fuel share)

/-- Evaluate the input-dependent ceiling without executing the contract
or enumerating smaller lengths. No state or transaction gas limit is needed. -/
def forecast (data : ByteArray) : Forecast :=
  if data.size < 2^256 then
    match (inspector c q.program calls.replies).infer fuel (specialize c data fuel) with
    | some a => .inspected a
    | none => .metered
  else .metered

def method (sig : Sig) (args : Values sig.params) : Forecast :=
  q.forecast (Request.method sig (Values.encode sig.params args)).data

/-- Recover the remaining variables by executing the compiled bytes in the
supplied world. Reverted transactions have charges. Rejections have none. -/
def charges (t : Envelope) (b : Evm.Block) (w : Evm.World) : Except String Charges := do
  return Charges.ofReceipt (← q.bill t b w).receipt

/-- Covers creation, calls, reverts and exceptional halts. Memory and
stack here include every interpreted frame. -/
def Exact : Prop :=
  ∀ {t : Envelope} {b : Evm.Block} {w : Evm.World} {r : Receipt t},
    q.Targets t w → transact calls.oracle t b w = .ok r →
    ∃ x, q.charges t b w = .ok x ∧ x.gas t = r.gasUsed ∧
      gasFloor t ≤ r.gasUsed ∧ r.gasUsed ≤ t.gas ∧
      r.memory ≤ Memory.capacity t.budget ∧ r.stack ≤ 1024

theorem exact : q.Exact := by
  intro t b w r target ran
  obtain ⟨bill, eq, same⟩ := billed target ran
  obtain ⟨paid, _, stack, memory⟩ := r.cost_bounds
  refine ⟨Charges.ofReceipt r, ?_, Charges.exact r, gasFloor_le r, paid,
    Memory.affordable.mpr ?_, stack⟩
  · rw [charges, eq, ← same]
    rfl
  · have := r.balance
    unfold Envelope.budget
    omega

/-- The forecast holds across all states and immutable values of the
installed runtime. Memory and stack in the forecast refer to the root. -/
def Bounded : Prop :=
  ∀ {t : Envelope} {b : Evm.Block} {w : Evm.World} {r : Receipt t}
    {addr : Address} {words : List U256},
    Installed c q.program addr words w → t.to = some addr →
    addr ∉ Evm.Fork.prague.system.precompiles → transact calls.oracle t b w = .ok r →
    let f := q.forecast t.data
    (f.budget t.budget).Holds 0 r.events ∧
    (∀ other, r.otherGas ≤ other → r.gasUsed ≤ f.ceiling t other) ∧
    (∀ a, f = .inspected a → a.budget.gas.eval r.otherGas ≤ t.budget →
      Evm.Fork.failed r.answer.result = false)

theorem bounded_forecast : q.Bounded := by
  intro t b w r addr words live sent ordinary ran f
  suffices h : (f.budget t.budget).Holds 0 r.events ∧
      (∀ a, f = .inspected a → a.budget.gas.eval r.otherGas ≤ t.budget →
        Evm.Fork.failed r.answer.result = false) by
    refine ⟨h.1, fun other cap => Nat.le_min.mpr ⟨r.cost_bounds.1, ?_⟩, h.2⟩
    apply Nat.le_trans (r.budget h.1).1
    unfold Receipt.ceiling
    cases (f.budget t.budget).gas <;> simp only [GasLimit.eval] <;> omega
  have fallback : (Budget.protocol t.budget).Holds 0 r.events :=
    Budget.universal r.answer.ledger (Nat.le_refl _) _
  unfold f forecast
  split
  · rename_i fits
    split
    · rename_i a found
      have selected := specialize_selects c fits fuel
      have cov := live.ensures sent ordinary ran selected
        ((inspector c q.program calls.replies).covers found)
      refine ⟨cov.holds a.fits_budget, ?_⟩
      intro a' h
      cases Forecast.inspected.inj h
      exact live.funded sent ordinary ran selected found a.fits_budget
    · exact ⟨fallback, by simp⟩
  · exact ⟨fallback, by simp⟩

end Build

/-- Every successful Prague compilation yields an executable gas
equation and a sound forecast. No assumption about the analysis depth,
termination of a source loop or success of the transaction is required. -/
theorem gas_equation {p : Compiled} (compiled : compile c share = .ok p)
    (provider : Calls := .prague) (depth : Nat := 4096) :
    ∃ q : Build c provider depth share,
      c.build provider depth share = .ok q ∧ q.program = p ∧ q.Exact ∧ q.Bounded := by
  let q := (Compilation.mk p compiled).inspect provider depth
  refine ⟨q, ?_, rfl, q.exact, q.bounded_forecast⟩
  unfold Contract.build Compilation.create
  split
  · rename_i _ eq
    cases compiled.symm.trans eq
  · rename_i _ eq
    cases Except.ok.inj (compiled.symm.trans eq)
    rfl

end Compile
end Omegyu
