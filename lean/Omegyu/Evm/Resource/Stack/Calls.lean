import Omegyu.Evm.Resource.Replies
import Omegyu.Evm.Resource.Pair

/-!
# Bounded calls in a frame

One fold over the same control-flow graph gives the cost as a function
of the reply size and a ceiling on the number of direct calls. Each
child contributes its whole subtree. Branches take a maximum.
-/

namespace Omegyu.Evm.Gas.Stack

open Replay

def multiplicity : Analysis.Algebra Tracked Nat where
  empty := 0
  join := max
  prepend _ _ a tail := a.invokes.toNat + tail

private theorem member {solve : Tracked → Option Nat} {s : Tracked} {next : List Tracked}
    {n : Nat} (ok : multiplicity.collect solve next = some n) (mem : s ∈ next) :
    ∃ k, solve s = some k ∧ k ≤ n := by
  induction next generalizing n with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨a, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, tail, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, first, Nat.le_max_left ..⟩
    obtain ⟨k, found, le⟩ := ih tail later
    exact ⟨k, found, Nat.le_trans le (Nat.le_max_right ..)⟩

variable {oracle : Oracle} {w : World} {d initial gas : Nat} {journal j : Journal}
  {root f : Frame} {budget : Option Nat} {limit : CallBound}
  {image : Image} {replies : Replies oracle} {s : Tracked} {fuel n : Nat}

private theorem first {x : Tracked} {k : Nat}
    (rep : (checked image replies).holds x w d j f)
    (found : (checked image replies).fold multiplicity k x = some 0) :
    (∀ sub, step f limits ≠ .call sub) ∧
    ∀ {j' t}, Follows oracle w d j f j' t → ∃ y l,
      (checked image replies).holds y w d j' t ∧
      (checked image replies).fold multiplicity l y = some 0 := by
  cases k with
  | zero => contradiction
  | succ k =>
    rw [Analysis.fold] at found
    obtain ⟨⟨a, next⟩, choice, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨tail, all, eq⟩ := Option.bind_eq_some_iff.mp rest
    have zero : a.invokes.toNat + tail = 0 := Option.some.inj eq
    simp only [checked] at choice
    split at choice <;> try contradiction
    obtain ⟨calls, _, _, follow⟩ := Tracked.sound (image := image) (w := w) (d := d)
      (x := x) (j := j) replies rep choice
    constructor
    · intro sub after
      rw [(calls sub after).1] at zero
      simp at zero
    intro j' t reach
    obtain ⟨y, mem, state⟩ := follow reach
    obtain ⟨n, hit, le⟩ := member all mem
    exact ⟨_, k, state, (show n = 0 by omega) ▸ hit⟩

/-- A leaf certificate rules out even a prefix ending at a call. -/
theorem noCall (rep : (checked image replies).holds s w d journal root)
    (found : (checked image replies).fold multiplicity fuel s = some 0)
    (here : Visit @oracle w d initial journal root gas j f budget) :
    ∀ sub, step f limits ≠ .call sub := by
  suffices ∃ y k, (checked image replies).holds y w d j f ∧
      (checked image replies).fold multiplicity k y = some 0 by
    obtain ⟨_, _, state, free⟩ := this
    exact (first state free).1
  induction here with
  | start => exact ⟨_, _, rep, found⟩
  | next _ _ after access ih =>
    obtain ⟨_, _, state, free⟩ := ih
    exact (first state free).2 (.next after access _)
  | call _ hit ih =>
    obtain ⟨_, _, state, free⟩ := ih
    exact False.elim ((first state free).1 _ hit.step)

private theorem mono {k : Nat} {xs : History} {b : Bounds}
    (h : (b.repeatCalls k).Covers xs) (le : k ≤ n) : (b.repeatCalls n).Covers xs :=
  h.weaken ⟨Nat.mul_le_mul_right _ le, Nat.le_refl _, Nat.le_refl _⟩

theorem children (bounds : LimitsChildren oracle w d initial journal root limit)
    (rep : (checked image replies).holds s w d j f)
    (found : (checked image replies).fold multiplicity fuel s = some n)
    (here : Visit @oracle w d initial journal root gas j f budget)
    {h : Height f} {out : Answer gas (active f)}
    (done : run oracle w (gas + 1) gas (Nat.lt_succ_self _) d j f h = .ok out) :
    (limit.total.repeatCalls n).Covers (out.ledger.events.children d) := by
  induction fuel generalizing s gas j f budget n with
  | zero => contradiction
  | succ fuel ih =>
    rw [Analysis.fold] at found
    obtain ⟨⟨a, next⟩, choice, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨tail, all, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    change (limit.total.repeatCalls (a.invokes.toNat + tail)).Covers _
    obtain ⟨_, _, follow⟩ := (checked image replies).sound rep h choice
    have cont {j' t k b} (reach : Follows oracle w d j f j' t)
        (visit : Visit @oracle w d initial journal root k j' t b)
        {ht : Height t} {result : Answer k (active t)}
        (ran : run oracle w (k + 1) k (Nat.lt_succ_self _) d j' t ht = .ok result) :
        (limit.total.repeatCalls tail).Covers (result.ledger.events.children d) := by
      obtain ⟨_, mem, nextState⟩ := follow reach
      obtain ⟨_, hit, le⟩ := member all mem
      exact mono (ih nextState hit visit ran) le
    have less := Nat.lt_succ_self gas
    rcases Fork.execution less h done with ⟨ok, first⟩ | ⟨_, burned⟩
    · rw [first.cons, History.children_cons]
      cases after : step f limits with
      | halt o =>
        rw [(Fork.termination less h done ok after).2.1]
        exact ⟨Nat.zero_le _, by simp [History.children]⟩
      | next t =>
        obtain ⟨_, _, _, access, _, _, ran, suffix, _⟩ := Fork.transition less h done ok after
        rw [suffix, List.nil_append]
        exact mono (cont (.next after access _) (here.next ok after access) ran) (Nat.le_add_left ..)
      | call sub =>
        obtain ⟨warm, access, o, u, j', left, bill, settlement, _, _, ran, suffix, _⟩ :=
          Fork.invocation less h done ok after
        obtain ⟨invokes, consumes⟩ := (checked_local rep choice).2 _ after
        have site : Call oracle w d gas j f sub o u j' left :=
          ⟨ok, after, consumes, warm, access, _, settlement⟩
        have body := (bounds here site access settlement).1
        have paid := Fork.child_bill settlement
        have child : limit.total.Covers (bill.events.children d) := by
          refine ⟨?_, fun e mem => body.2 e (List.mem_filter.mp mem).1⟩
          have charged := bill.paid
          have bound := body.1
          omega
        have rest := cont (.call after access _ settlement) (here.call site) ran
        rw [suffix, History.children_append, invokes]
        simpa [Bounds.seq, Bounds.repeatCalls, Nat.add_mul] using child.seq rest
    · rw [burned.2.2, History.children_cons]
      exact ⟨Nat.zero_le _, by simp [History.children]⟩

end Omegyu.Evm.Gas.Stack
