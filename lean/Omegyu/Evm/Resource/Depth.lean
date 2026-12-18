import Omegyu.Evm.Resource.History
import Omegyu.Evm.Fork.Conformance

/-!
# Isolation of frame costs

Entering a child increases depth. Its interpreter, any oracle and code
deposit contribute no instruction at the parent's depth. The continuation
resumes at the original depth with all unspent child gas.
-/

namespace Omegyu.Evm.Fork

open Gas

variable {fork : Fork} {oracle : Oracle fork} {w : World} {j : Journal} {f : Frame}
  {g d n : Nat} {out : Answer g (active f)}

theorem Recorded.cons (first : Recorded fork w j f d out) :
    out.ledger.events = .instruction d f.pc f.stack.length (fork.spec.memory f)
      (localDebit fork w j f) :: out.ledger.events.tail := by
  unfold Recorded at first
  cases eq : out.ledger.events <;> simp [eq] at first ⊢
  exact first

/-- Every nonterminal step spends some local gas. -/
theorem local_positive (h : Height f) (ok : Admitted fork w j f g)
    (next : ∀ o, step f limits fork.isa.decode fork.isa.plan ≠ .halt o) :
    0 < localDebit fork w j f := by
  let q := quote w j f ((fork.arguments f).mpr ok.1)
  rw [← local_cost fork q h]
  apply Nat.pos_of_ne_zero
  intro free
  obtain ⟨o, halt⟩ := progress (fork := fork) q free
  exact next o halt

theorem grant_funded (h : Height f) (ok : Admitted fork w j f g) :
    localDebit fork w j f + grant fork f (g - fork.spec.debit w j f) ≤ g := by
  let q := quote w j f ((fork.arguments f).mpr ok.1)
  have yes := ((fork.instruction q h).admission g).mpr ok.2.1
  let s := splitGas g q.own q.terms.action (q.within yes).1
  obtain ⟨sent, paid⟩ := forwarding fork q h s
  rw [← local_cost fork q h, ← sent]
  omega

private theorem ite_depth {p : Prop} [Decidable p] {x y : Answer g 0}
    (yes : x.ledger.events.Within d) (no : y.ledger.events.Within d) :
    (if p then x else y).ledger.events.Within d := by
  by_cases h : p
  · rw [ite_eq_left h]; exact yes
  · rw [ite_eq_right h]; exact no

private theorem deposit_depth {b : Answer g 0} (ok : b.ledger.events.Within d) :
    (b.deposit fork).ledger.events.Within d := by
  obtain ⟨l, exit, ledger⟩ := b
  cases exit with
  | returned code world journal =>
    simp only [Answer.deposit]
    apply ite_depth
    · exact ok.append (History.fee _ _)
    apply ite_depth <;> exact ok.append (History.fee _ _)
  | reverted | failed => exact ok

private def AtDepth (oracle : Oracle fork) (g : Nat) : Prop :=
  ∀ {w d j f} {h : Height f} {out : Answer g (active f)},
    run oracle w (g + 1) g (Nat.lt_succ_self _) d j f h = .ok out →
      out.ledger.events.Within d

private theorem source_depth (ih : AtDepth oracle g) {r : Request g fork} {b : Answer g 0}
    (src : Source oracle r b) : b.ledger.events.Within r.depth := by
  unfold Source at src
  split at src
  · obtain ⟨reply, _, rfl⟩ := src
    exact History.reply _ _
  obtain ⟨body, rfl, run⟩ := src
  have inner : body.ledger.events.Within r.depth := by
    split at run
    · rw [run.2.1]; exact History.empty _
    · obtain ⟨actual, done, same, _⟩ := run
      rw [← same]
      exact ih done
  apply ite_depth
  · exact deposit_depth inner
  · exact inner

private theorem child_depth (ih : AtDepth oracle g) {r : Request g fork} {b : Answer g 0}
    (child : Child oracle r b) : b.ledger.events.Within r.depth := by
  unfold Child at child
  split at child
  · exact source_depth ih (source child)
  · rw [child]
    apply ite_depth
    · exact deposit_depth (History.reply _ _)
    · exact History.reply _ _

private theorem settlement_depth (ih : AtDepth oracle g) {entry : Entry g fork}
    {o u j' l xs} (settled : Settlement oracle f j entry o u j' l xs)
    {a : Action} {sub : Subcall} (eq : enter g w d f j a sub fork = entry) :
    History.Within (d + 1) xs := by
  cases settled with
  | refused => exact History.empty _
  | collision => exact History.fee _ _
  | @completed r rollback b child =>
    have depth : r.depth = d + 1 := by
      unfold enter at eq
      dsimp only at eq
      repeat' first | split at eq | contradiction
      all_goals cases eq; rfl
    rw [← depth]
    exact child_depth ih child

private theorem depth (oracle : Oracle fork) (g : Nat) : AtDepth oracle g := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    intro w d j f h out done
    have less := Nat.lt_succ_self g
    rcases execution less h done with ⟨ok, first⟩ | ⟨_, burned⟩
    · rw [first.cons]
      apply History.Within.cons
      cases after : step f limits fork.isa.decode fork.isa.plan with
      | halt o =>
        rw [(termination less h done ok after).2.1]
        exact History.empty _
      | next t =>
        have pos := local_positive h ok (by simp [after])
        have paid := grant_funded h ok
        obtain ⟨_, _, j', _, ht, rest, run, suffix, _⟩ := transition less h done ok after
        rw [suffix, List.nil_append]
        exact ih _ (by omega) run
      | call sub =>
        have pos := local_positive h ok (by simp [after])
        have paid := grant_funded h ok
        obtain ⟨warm, _, o, u, j', left, bill, settled, ht, rest, run, suffix, _⟩ :=
          invocation less h done ok after
        have charged := bill.remaining
        have child := settlement_depth (ih _ (by omega)) settled rfl
        rw [suffix]
        exact (child.weaken (Nat.le_succ d)).append (ih _ (by omega) run)
    · rw [burned.2.2]
      exact (History.empty _).cons

/-- Applies to arbitrary initial storage, callees and nesting. -/
theorem run_depth (less : g < n) (h : Height f)
    (done : run oracle w n g less d j f h = .ok out) : out.ledger.events.Within d := by
  apply depth oracle g (w := w) (j := j) (f := f) (h := h)
  rw [run_unique oracle w _ n _ less]
  exact done

/-- No child, including one that reenters the same account, is charged
as an instruction of its parent. -/
theorem child_bill {a : Action} {sub : Subcall} {o u j' l xs}
    (settled : Settlement oracle f j (enter g w d f j a sub fork) o u j' l xs) :
    History.own d xs = [] ∧ (History.children d xs).gross + l = g := by
  have child := settlement_depth (depth oracle g) settled rfl
  refine ⟨child d (Nat.lt_succ_self _), ?_⟩
  rw [child.charge]
  generalize enter g w d f j a sub fork = e at settled
  cases settled with
  | refused => exact Nat.zero_add _
  | collision => exact Nat.add_zero _
  | @completed _ _ b _ => exact b.ledger.paid

end Omegyu.Evm.Fork
