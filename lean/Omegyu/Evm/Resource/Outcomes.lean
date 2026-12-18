import Omegyu.Evm.Resource.Analysis

/-!
# Separating bounds by frame outcome

A missing estimate for an exit in a complete report rules out that exit.
Failure of the analysis itself is separate. A local out-of-gas fault
can occur before a method reaches the branch which would return or revert.
-/

namespace Omegyu.Evm.Gas

abbrev Outcomes := Ending → Option Estimate

namespace Outcomes

def combine : Option Estimate → Option Estimate → Option Estimate
  | some a, some b => some (a.join b)
  | some a, none => some a
  | none, b => b

def join (x y : Outcomes) : Outcomes := fun e => combine (x e) (y e)

/-- Zero further work after an ordinary halt or an exceptional burn.
Other outcomes must come from a successor. -/
def stop (terminal : Option Ending) : Outcomes := fun e =>
  if e = .failed ∨ terminal = some e then some {} else none

def algebra {σ : Type} : Analysis.Algebra σ Outcomes where
  empty := fun _ => none
  join := join
  prepend _ terminal a tail := fun e => ((join (stop terminal) tail) e).map a.seq

variable {fork : Fork} {oracle : Oracle fork} {w : World} {d : Nat} {j : Journal}
  {f : Frame} {xs : History} {bad : Bool} {before : Nat} {a : Estimate}

theorem left (c : a.Covers before d xs bad) (b : Option Estimate) :
    ∃ v, combine (some a) b = some v ∧ v.Covers before d xs bad := by
  cases b
  · exact ⟨_, rfl, c⟩
  · exact ⟨_, rfl, c.join_left _⟩

theorem right (c : a.Covers before d xs bad) (b : Option Estimate) :
    ∃ v, combine b (some a) = some v ∧ v.Covers before d xs bad := by
  cases b
  · exact ⟨_, rfl, c⟩
  · exact ⟨_, rfl, c.join_right _⟩

theorem member {σ : Type} {s : σ} {states : List σ} {report : Outcomes}
    {solve : σ → Option Outcomes}
    (ok : ∀ {answer}, solve s = some answer → Partitioned oracle w d j f answer)
    (all : algebra.collect solve states = some report) (mem : s ∈ states) :
    Partitioned oracle w d j f report := by
  induction states generalizing report with
  | nil => contradiction
  | cons first rest ih =>
    obtain ⟨l, head, suffix⟩ := Option.bind_eq_some_iff.mp all
    obtain ⟨r, tail, eq⟩ := Option.bind_eq_some_iff.mp suffix
    cases eq
    intro g height out done
    change ∃ v, combine (l out.result.ending) (r out.result.ending) = some v ∧ _
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨a, found, cost⟩ := ok head done
      rw [found]
      exact left cost _
    · obtain ⟨a, found, cost⟩ := ih tail later done
      rw [found]
      exact right cost _

private theorem possible {e : Ending} {terminal : Option Ending}
    (ok : e = .failed ∨ terminal = some e) (tail : Outcomes) :
    ∃ b, join (stop terminal) tail e = some b := by
  simp only [join, stop, ite_eq_left ok]
  cases tail e <;> exact ⟨_, rfl⟩

end Outcomes

namespace Analysis

variable {fork : Fork} {oracle : Oracle fork} {σ : Type}

def outcomes (model : Analysis σ oracle) := model.fold Outcomes.algebra

theorem partition (model : Analysis σ oracle) {s : σ} {report : Outcomes}
    {w : World} {d : Nat} {j : Journal} {f : Frame} {fuel : Nat}
    (represents : model.holds s w d j f) (found : model.outcomes fuel s = some report) :
    Partitioned oracle w d j f report := by
  induction fuel generalizing s j f report with
  | zero => contradiction
  | succ n ih =>
    rw [outcomes, fold] at found
    obtain ⟨⟨a, next⟩, chosen, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨tail, all, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    intro g height out done
    obtain ⟨closed, price, follow⟩ := model.sound represents height chosen
    refine price.partition (cost := Outcomes.join (Outcomes.stop (model.terminal s)) tail)
      (Outcomes.possible (.inl rfl) _)
      (fun after terminal => Outcomes.possible (.inr (closed after terminal)) _) ?_ done
    intro j' t reach grant room result ran
    obtain ⟨x, mem, nextState⟩ := follow reach
    obtain ⟨b, hit, cost⟩ := Outcomes.member (fun r => ih nextState r) all mem ran
    unfold Outcomes.join
    rw [hit]
    exact Outcomes.right cost _

end Analysis
end Omegyu.Evm.Gas
