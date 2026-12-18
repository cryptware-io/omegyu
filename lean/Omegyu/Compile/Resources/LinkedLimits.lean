import Omegyu.Compile.Resources.MethodTable

/-!
# Declarative limits on linked methods

The default is the inferred bound. A total covers the entire execution
tree. An additive limit constrains the caller's own work. Stack and memory
limits apply to the highest frame peaks, including all descendants.
-/

namespace Omegyu.Compile

open Evm.Gas
open Resources (Limits)

structure MethodLimit where
  sig : Sig
  limits : Limits

def MethodLimit.method (sig : Sig) (limits : Limits) : MethodLimit := ⟨sig, limits⟩

namespace MethodLimit

def budget (l : MethodLimit) (p : FrameCost) : Budget :=
  l.limits.fill ⟨.total p.bound.total.gas, p.bound.total.memory, p.bound.total.stack⟩

def Fits (l : MethodLimit) (p : FrameCost) : Prop :=
  let b := l.budget p
  p.bound.total.stack ≤ b.stack ∧ p.bound.total.memory ≤ b.memory ∧
  match b.gas with
  | .total n => p.bound.total.gas ≤ n
  | .plusCalls n => p.own.localGas ≤ n

instance (l : MethodLimit) (p : FrameCost) : Decidable (l.Fits p) := by
  unfold Fits
  dsimp only
  split <;> infer_instance

private def describe (b : Budget) : String :=
  let amount := match b.gas with
    | .total n => s!"{n} total"
    | .plusCalls n => s!"{n} plus calls"
  s!"{amount}, {b.stack} stack, {b.memory} memory"

def error (l : MethodLimit) (p : FrameCost) : String :=
  let b := p.bound.total
  s!"{l.sig.name} exceeds its linked limits.\n" ++
  s!"  Declared {describe (l.budget p)}\n" ++
  s!"  Inferred {describe ⟨.total b.gas, b.memory, b.stack⟩}\n" ++
  s!"  Gas breakdown {p.own.localGas} local + {p.children.gas} in children"

theorem Fits.holds {l : MethodLimit} {p : FrameCost} {d : Nat} {xs : History} {bad : Bool}
    (ok : l.Fits p) (covers : p.Covers d xs bad) :
    (l.budget p).Holds d xs ∧
      ∀ e ∈ xs, e.height ≤ (l.budget p).stack ∧ e.size ≤ (l.budget p).memory := by
  obtain ⟨stack, memory, gas⟩ := ok
  have peaks := covers.total.2
  have high : ∀ e ∈ xs, e.height ≤ (l.budget p).stack ∧ e.size ≤ (l.budget p).memory :=
    fun e mem => ⟨Nat.le_trans (peaks e mem).1 stack, Nat.le_trans (peaks e mem).2 memory⟩
  refine ⟨⟨?_, History.peak_le.mpr fun e mem => (high e (List.mem_filter.mp mem).1).2,
    History.peak_le.mpr fun e mem => (high e (List.mem_filter.mp mem).1).1⟩, high⟩
  cases kind : (l.budget p).gas <;> rw [kind] at gas
  · exact Nat.le_trans covers.total.1 gas
  · have debit := covers.own.debit
    simp only [Nat.zero_max, show Memory.price 0 = 0 from rfl, Nat.add_zero] at debit
    rw [History.split d]
    exact Nat.add_le_add_right (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) debit) gas) _

end MethodLimit

variable {calls : Calls} {e : Endpoint calls} {resolve : Sig → Option (Dependency calls)}
  {caps : List MethodLimit}

namespace MethodTable

def Honors (table : MethodTable e resolve) (l : MethodLimit) : Prop :=
  ∃ h : l.sig ∈ e.contract.methods.map Method.sig, l.Fits (table.get l.sig h).price

def check (table : MethodTable e resolve) (limits : List MethodLimit) :
    Except String (PLift (∀ l ∈ limits, table.Honors l)) :=
  match limits with
  | [] => .ok ⟨by simp⟩
  | l :: rest => do
    if h : l.sig ∈ e.contract.methods.map Method.sig then
      let cost := (table.get l.sig h).price
      if ok : l.Fits cost then
        let next ← table.check rest
        return ⟨by
          intro cap mem
          rcases List.mem_cons.mp mem with rfl | later
          · exact ⟨h, ok⟩
          · exact next.down cap later⟩
      throw (l.error cost)
    else
      throw s!"No installed method matches {l.sig.name} with that signature"

end MethodTable

structure Linked (e : Endpoint calls) (resolve : Sig → Option (Dependency calls))
    (caps : List MethodLimit) extends MethodTable e resolve where
  unique : (caps.map MethodLimit.sig).Nodup
  honors : ∀ l ∈ caps, toMethodTable.Honors l

def Endpoint.certifyLinks (e : Endpoint calls) (resolve : Sig → Option (Dependency calls))
    (caps : List MethodLimit := []) : Except String (Linked e resolve caps) := do
  if unique : (caps.map MethodLimit.sig).Nodup then
    let table ← e.methodTable resolve
    let checked ← table.check caps
    return ⟨table, unique, checked.down⟩
  throw "Duplicate limits for a linked method"

/-- Using the declaration requires no separate proof about its numbers. -/
theorem Linked.bounded (release : Linked e resolve caps) {l : MethodLimit} (declared : l ∈ caps)
    {addr : Address} {w : Evm.World} {t : Envelope} {b : Evm.Block} {r : Receipt t}
    (code : w.CodeAt addr e.code) (sent : t.to = some addr)
    (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact calls.oracle t b w = .ok r)
    (selected : (Resources.Route.method l.sig).Selects t.data)
    (backing : Dependency.Assumes (resolve l.sig) (Network.entry e b w addr r)) :
    ∃ installed : l.sig ∈ e.contract.methods.map Method.sig,
      let price := (release.get l.sig installed).price
      let budget := l.budget price
      l.limits.Matches budget ∧ budget.Holds 0 r.events ∧
      r.stack ≤ budget.stack ∧ r.memory ≤ budget.memory ∧
      r.gasUsed ≤ r.ceiling budget := by
  obtain ⟨installed, fits⟩ := release.honors l declared
  have covered := (release.get l.sig installed).measure code sent ordinary billed selected backing
  obtain ⟨ok, peaks⟩ := fits.holds covered
  have charged := (r.budget ok).1
  refine ⟨installed, l.limits.matches_fill _, ok, r.stack_le.mpr (fun e h => (peaks e h).1),
    r.memory_le.mpr (fun e h => (peaks e h).2), ?_⟩
  exact charged

end Omegyu.Compile
