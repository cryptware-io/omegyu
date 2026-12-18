import Omegyu.Evm.Resource.Estimate

/-!
# A local proof rule for bounds on metered bytecode

Each instruction pays for its own work and the change in active
memory. A call has one successor in the current frame for each possible
settlement. The rule does not require the callee's code or a bound on
its instruction count.
-/

namespace Omegyu.Evm.Gas

open Fork (Admitted localDebit)

variable {fork : Fork} {oracle : Oracle fork} {w : World} {d : Nat}
  {j : Journal} {f : Frame} {a b : Estimate}

/-- A bound on all runs from a concrete machine state, with any initial
grant. A missing native input does not produce a bill. -/
def Safe (oracle : Oracle fork) (w : World) (d : Nat) (j : Journal) (f : Frame)
    (a : Estimate) : Prop :=
  ∀ {g : Nat} {h : Height f} {out : Answer g (active f)},
    run oracle w (g + 1) g (Nat.lt_succ_self _) d j f h = .ok out →
      a.Covers (active f) d out.ledger.events (Fork.failed out.result)

/-- A local estimate must account for the admission threshold as well
as the charge. For example SSTORE can require more than it charges. -/
structure LocalPrice (fork : Fork) (w : World) (j : Journal) (f : Frame) (a : Estimate) : Prop where
  stack : f.stack.length ≤ a.stack
  ready : (fork.spec.format f).2.2.1 ≤ f.stack.length
  valid : Fork.fault fork f (step f limits fork.isa.decode fork.isa.plan) = false
  memory : fork.spec.memory f ≤ max (active f) a.memory
  work : max (fork.spec.debit w j f) (fork.spec.minimum w j f) + Memory.price (active f) ≤
    a.work + Memory.price (fork.spec.memory f)

/-- A grant is an upper bound on spending for any oracle. -/
structure Reserved (fork : Fork) (w : World) (j : Journal) (f : Frame) (a : Estimate) : Prop
    extends LocalPrice fork w j f a where
  child : ∀ available, a.Allows (fork.grant f available)

/-- The billed amount can be smaller than the grant. The bound must hold
for every settlement under the selected interpreter, including burns. -/
structure Priced (oracle : Oracle fork) (w : World) (j : Journal) (f : Frame) (a : Estimate) : Prop
    extends LocalPrice fork w j f a where
  child : ∀ {sub warm d o u j' left xs}, step f limits fork.isa.decode fork.isa.plan = .call sub →
    ∀ available, Fork.Settlement oracle f warm
      (enter (fork.grant f available) w d f warm (fork.spec.action f) sub fork) o u j' left xs →
    a.Allows (fork.grant f available - left)

/-- The next frame state after an ordinary instruction or a full
child settlement. An exceptional child still resumes its caller. -/
inductive Follows (oracle : Oracle fork) (w : World) (d : Nat) (j : Journal) (f : Frame) :
    Journal → Frame → Prop where
  | next {t warm} (after : step f limits fork.isa.decode fork.isa.plan = .next t)
      (access : Accesses fork.spec w j f warm) (remaining : Nat) :
      Follows oracle w d j f warm (observe (opcode f fork.isa) remaining t)
  | call {sub warm o u j' l xs} (after : step f limits fork.isa.decode fork.isa.plan = .call sub)
      (access : Accesses fork.spec w j f warm) (available : Nat)
      (settled : Fork.Settlement oracle f warm
        (enter (fork.grant f available) w d f warm (fork.spec.action f) sub fork) o u j' l xs) :
      Follows oracle w d j f j' (sub.resume o u)

private theorem no_fault {o : Outcome} {warm : Journal} {l : Nat} {result : Exit l}
    (ok : Fork.Closed fork f o warm result) : Fork.failed result = false := by
  unfold Fork.Closed at ok
  split at ok
  · obtain ⟨_, _, rfl, _⟩ := ok
    rfl
  · cases o <;> cases ok <;> rfl

/-- A frame either returns, executes REVERT or fails exceptionally.
A reverted child can still be followed by a successful parent return. -/
inductive Ending where
  | returned
  | reverted
  | failed
  deriving DecidableEq, Repr, Inhabited

def Exit.ending : Exit n → Ending
  | .returned .. => .returned
  | .reverted .. => .reverted
  | .failed .. => .failed

theorem Exit.failed_iff {n : Nat} (x : Exit n) : x.ending = .failed ↔ Fork.failed x = true := by
  cases x <;> simp [Exit.ending, Fork.failed]

/-- Each possible outcome must have a certificate. Omitting a case
requires proving that the corresponding exit is unreachable. -/
def PartitionedAt (oracle : Oracle fork) (w : World) (d : Nat) (j : Journal) (f : Frame)
    (g : Nat) (cost : Ending → Option Estimate) : Prop :=
  ∀ {h : Height f} {out : Answer g (active f)},
    run oracle w (g + 1) g (Nat.lt_succ_self _) d j f h = .ok out →
      ∃ a, cost out.result.ending = some a ∧
        a.Covers (active f) d out.ledger.events (Fork.failed out.result)

def Partitioned (oracle : Oracle fork) (w : World) (d : Nat) (j : Journal) (f : Frame)
    (cost : Ending → Option Estimate) : Prop :=
  ∀ {g}, PartitionedAt oracle w d j f g cost

variable {cost : Ending → Option Estimate}

private theorem resume {t : Frame} {j' : Journal} {g n budget : Nat}
    {out : Answer g n} {prior : History}
    (safe : PartitionedAt oracle w d j' t budget cost)
    (suffix : Fork.Suffix oracle w d j' t budget out prior)
    (size : active t = fork.spec.memory f) :
    ∃ rest b, out.ledger.events.tail = prior ++ rest ∧ cost out.result.ending = some b ∧
      b.Covers (fork.spec.memory f) d rest (Fork.failed out.result) := by
  obtain ⟨ht, x, done, trace, same⟩ := suffix
  obtain ⟨b, eq, covers⟩ := safe done
  have kind := congrArg (fun p : (n : Nat) × Exit n => p.2.ending) same
  have bad := congrArg (fun p : (n : Nat) × Exit n => Fork.failed p.2) same
  exact ⟨_, b, trace, kind ▸ eq, by rw [← size, ← bad]; exact covers⟩

/-- One step adds its work only to paths reaching the corresponding
outcome. The fault case accounts for an exhausted budget at this step. -/
theorem Priced.partitionAt {g : Nat} (price : Priced oracle w j f a)
    (fault : ∃ b, cost .failed = some b)
    (halt : ∀ {o warm n} {result : Exit n},
      step f limits fork.isa.decode fork.isa.plan = .halt o →
      Fork.Closed fork f o warm result → ∃ b, cost result.ending = some b)
    (next : ∀ {t warm}, Admitted fork w j f g →
      step f limits fork.isa.decode fork.isa.plan = .next t →
      Accesses fork.spec w j f warm →
      let k := g - localDebit fork w j f
      PartitionedAt oracle w d warm (observe (opcode f fork.isa) k t) k cost)
    (call : ∀ {sub warm o u j' left xs}, Admitted fork w j f g →
      step f limits fork.isa.decode fork.isa.plan = .call sub →
      Accesses fork.spec w j f warm →
      let sent := fork.grant f (g - fork.spec.debit w j f)
      Fork.Settlement oracle f warm
        (enter sent w d f warm (fork.spec.action f) sub fork) o u j' left xs →
      PartitionedAt oracle w d j' (sub.resume o u) (g - localDebit fork w j f - sent + left) cost) :
    PartitionedAt oracle w d j f g (fun e => (cost e).map a.seq) := by
  intro h out done
  have less := Nat.lt_succ_self g
  have work := price.work
  rcases Fork.execution less h done with ⟨ok, first⟩ | ⟨no, burned⟩
  · have paid : localDebit fork w j f + Memory.price (active f) ≤
        a.work + Memory.price (fork.spec.memory f) := by unfold localDebit; omega
    dsimp only
    cases after : step f limits fork.isa.decode fork.isa.plan with
    | halt o =>
      obtain ⟨_, last, warm, _, closed⟩ := Fork.termination less h done ok after
      obtain ⟨b, found⟩ := halt after closed
      refine ⟨a.seq b, by rw [found]; rfl, ?_⟩
      rw [first.cons, last, no_fault closed]
      exact Estimate.prepend (child := []) (xs := []) price.stack price.memory paid
        rfl a.free (Estimate.empty b)
    | next t =>
      obtain ⟨_, size, warm, access, suffix⟩ := Fork.transition less h done ok after
      obtain ⟨rest, b, trace, found, safe⟩ := resume (next ok after access) suffix size
      refine ⟨a.seq b, by rw [found]; rfl, ?_⟩
      rw [first.cons, trace]
      exact Estimate.prepend (child := []) price.stack price.memory paid rfl a.free safe
    | call sub =>
      obtain ⟨warm, access, o, u, j', l, bill, settled, suffix⟩ :=
        Fork.invocation less h done ok after
      have size := (fork.instruction (quote w j f ((fork.arguments f).mpr ok.1)) h).memory
      rw [← fork.rules.checked.semantics, after] at size
      obtain ⟨rest, b, trace, found, safe⟩ :=
        resume (call ok after access settled) suffix (size o u)
      obtain ⟨sep, charged⟩ := Fork.child_bill settled
      refine ⟨a.seq b, by rw [found]; rfl, ?_⟩
      rw [first.cons, trace]
      refine Estimate.prepend price.stack price.memory paid sep ?_ safe
      intro k eq
      have := price.child after _ settled k eq
      omega
  · obtain ⟨b, found⟩ := fault
    have why := out.result.failed_iff.mpr burned.2.1
    refine ⟨a.seq b, by simp only [why, found, Option.map_some], ?_⟩
    rw [burned.2.1, burned.2.2]
    apply Estimate.burn price.stack
    have short : ¬fork.spec.affordable w j f g := fun enough =>
      no ⟨price.ready, enough, price.valid⟩
    unfold InstructionSpec.affordable at short
    have := Memory.monotone price.memory
    omega

/-- Without a restriction on the grant it suffices to cover every successor. -/
theorem Priced.partition (price : Priced oracle w j f a)
    (fault : ∃ b, cost .failed = some b)
    (halt : ∀ {o warm n} {result : Exit n},
      step f limits fork.isa.decode fork.isa.plan = .halt o →
      Fork.Closed fork f o warm result → ∃ b, cost result.ending = some b)
    (tail : ∀ {j' t}, Follows oracle w d j f j' t → Partitioned oracle w d j' t cost) :
    Partitioned oracle w d j f (fun e => (cost e).map a.seq) :=
  fun {_} => price.partitionAt fault halt
    (fun _ after access => tail (.next after access _))
    (fun _ after access settled => tail (.call after access _ settled))

theorem Priced.cons (price : Priced oracle w j f a)
    (tail : ∀ {j' t}, Follows oracle w d j f j' t → Safe oracle w d j' t b) :
    Safe oracle w d j f (a.seq b) := by
  intro g height out done
  obtain ⟨value, eq, covered⟩ := price.partition (oracle := oracle) (d := d) (cost := fun _ => some b)
    ⟨_, rfl⟩ (fun _ _ => ⟨_, rfl⟩)
    (fun reached _ _ _ suffix => ⟨b, rfl, tail reached suffix⟩) done
  cases eq
  exact covered

end Omegyu.Evm.Gas
