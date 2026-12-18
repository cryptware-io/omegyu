import Omegyu.Evm.Resource.Stack.Calls

/-!
# A caller's resource equation

Evaluate the caller at the maximum child reply length. Add the children's
gross gas, take the maximum stack and memory peaks, and expose only the
caller's own memory to its parent. The same equation works with variables
for unknown children and with closed certificates.
-/

namespace Omegyu.Evm.Gas

structure FrameCost where
  own : Estimate
  children : Bounds
  deriving Repr

namespace FrameCost

def bound (p : FrameCost) : CallBound :=
  ⟨Bounds.seq ⟨p.own.localGas, p.own.stack, p.own.memory⟩ p.children, p.own.memory⟩

def budget (p : FrameCost) : Budget :=
  ⟨.total p.bound.total.gas, p.own.memory, p.own.stack⟩

structure Covers (p : FrameCost) (d : Nat) (xs : History) (bad : Bool) : Prop where
  own : p.own.Covers 0 d xs bad
  children : p.children.Covers (xs.children d)

variable {p : FrameCost} {xs : History} {d : Nat} {bad : Bool}

theorem Covers.total (h : p.Covers d xs bad) : p.bound.total.Covers xs := by
  have localCost := h.own.debit
  have childCost := h.children.1
  simp only [Nat.zero_max, show Memory.price 0 = 0 from rfl, Nat.add_zero] at localCost
  refine ⟨?_, ?_⟩
  · rw [History.split d]
    exact Nat.add_le_add (Nat.le_trans (Nat.le_add_right _ _) localCost) childCost
  intro e mem
  by_cases here : e.atDepth d
  · obtain ⟨stack, memory⟩ := h.own.peak e (List.mem_filter.mpr ⟨mem, here⟩)
    rw [Nat.zero_max] at memory
    exact ⟨Nat.le_trans stack (Nat.le_max_left ..), Nat.le_trans memory (Nat.le_max_left ..)⟩
  · obtain ⟨stack, memory⟩ := h.children.2 e (List.mem_filter.mpr ⟨mem, by simp [here]⟩)
    exact ⟨Nat.le_trans stack (Nat.le_max_right ..), Nat.le_trans memory (Nat.le_max_right ..)⟩

theorem Covers.holds (h : p.Covers d xs bad) : p.budget.Holds d xs := by
  have peaks := (h.own.holds p.own.fits_budget).2
  exact ⟨h.total.1, peaks⟩

theorem Covers.funded {g : Nat} {out : Answer g 0}
    (h : p.Covers d out.ledger.events (Fork.failed out.result))
    (enough : p.bound.total.gas ≤ g) : Fork.failed out.result = false :=
  Estimate.funded h.own (Nat.le_trans (Nat.add_le_add_left h.children.1 _) enough)

end FrameCost

namespace Stack

structure Formula where
  own : ReplyCost
  calls : Nat
  deriving Repr

def Formula.eval (formula : Formula) (child : CallBound) : FrameCost :=
  ⟨formula.own.eval child.reply, child.total.repeatCalls formula.calls⟩

variable {oracle : Oracle} {image : Image} {replies : Replies oracle}
    {s : Tracked} {fuel : Nat} {w : World} {d g : Nat} {j : Journal} {f : Frame}

/-- Compute the two coefficients in a single memoized traversal. -/
def formula (image : Image) (replies : Replies oracle) (fuel : Nat) (s : Tracked) :
    Option Formula :=
  ((checked image replies).fold ((replyAlgebra image).pair multiplicity) fuel s).map
    fun (own, calls) => ⟨own, calls⟩

theorem Formula.count {q : Formula} (found : formula image replies fuel s = some q) :
    (checked image replies).fold multiplicity fuel s = some q.calls := by
  obtain ⟨⟨own, count⟩, folded, rfl⟩ := Option.map_eq_some_iff.mp found
  have calls := ((checked image replies).fold_pair (replyAlgebra image) multiplicity fuel s).2
  rw [folded] at calls
  exact calls.symm

theorem formula_sound {q : Formula} {limit : CallBound}
    (found : formula image replies fuel s = some q)
    (rep : (checked image replies).holds s w d j f)
    (empty : f.returndata.size = 0) (fresh : active f = 0)
    (bounds : Replay.LimitsChildren oracle w d g j f limit)
    {h : Height f} {out : Answer g (active f)}
    (done : run oracle w (g + 1) g (Nat.lt_succ_self _) d j f h = .ok out) :
    (q.eval limit).Covers d out.ledger.events (Fork.failed out.result) ∧
      out.result.visible.outputSize ≤ 32 * (q.eval limit).bound.reply := by
  obtain ⟨⟨own, count⟩, folded, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨localCost, calls⟩ :=
    (checked image replies).fold_pair (replyAlgebra image) multiplicity fuel s
  rw [folded, Option.map_some] at localCost calls
  have cov := byReply_sound rep localCost.symm (bounds.buffers empty) done
  conv at cov => arg 2; rw [fresh]
  refine ⟨⟨cov, children bounds rep calls.symm .start done⟩, ?_⟩
  apply Fork.run_output h done
  intro e mem
  have high := (cov.peak e mem).2
  rw [Nat.zero_max] at high
  exact high

end Stack
end Omegyu.Evm.Gas
