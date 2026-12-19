import Examples.Assets.Wrapped.Laws
import Omegyu.Compile.Law.Sound.Invariant

/-!
# Invariants of different systems

The tests cover exact balances, two deployments in a shared world and a
history-dependent property of a system with nondeterministic outcomes.

With passing controls, admitting donations broke `exact_balance` and
requiring equality broke `rejects_donations`. Counting the same address
or the same ledger twice broke `covered`. Recording the request instead
of the actual payment broke `conserved`.
-/

namespace Tests.Transitions

open Omegyu Omegyu.Dsl Omegyu.Compile Omegyu.Compile.Lifetime

namespace Exact

structure IReserve where
  opening : View U256
  deriving Interface

def setup : Constructor [] U256 := etherOf self

def impl : IReserve.Impl.Given U256 where
  opening := immutable

def reserve : Contract := impl.module.deployed "Reserve" setup

def unchanged (s : State) : Prop := s.immutables = [s.balance]

/-- A view-only contract can record its opening balance. It stays
exact only when settlement and outside activity leave the balance alone. -/
theorem exact_balance : Invariant reserve unchanged (adjust := Eq) where
  initial := by
    intro args ctx s v post _ _ run
    change Except.ok (s.holds ctx.self ctx.self, s) =
      (Except.ok (v, post) : Except Failure (U256 × State)) at run
    simp only [State.holds, State.account, ↓reduceIte] at run
    cases run
    rfl
  credit := by rintro _ _ _ _ rfl prior; exact prior
  entries := by invariant_entries

/-- A single unsolicited wei suffices to invalidate the default policy. -/
theorem rejects_donations : ¬ Invariant reserve unchanged := by
  intro cert
  have impossible := cert.credit (fun _ => 0) [0] 0 1 (by decide) rfl
  exact (by decide : ([0] : List U256) ≠ [1]) impossible

end Exact

namespace Pair

open Examples.Wrapped

/-- The two source stores describe different addresses in one EVM world. -/
structure Joint where
  world : Evm.World
  left : Loc → U256
  right : Loc → U256

def Joint.fst (s : Joint) : Position := ⟨s.world, s.left⟩
def Joint.snd (s : Joint) : Position := ⟨s.world, s.right⟩

variable {a b : Address}

/-- The other account observes an environment step with the same
resulting world. Its frame and balance obligations still apply. -/
def first : Sum (Call a) (Call b) → Sum (Call a) Unit := Sum.map id (fun _ => ())
def second : Sum (Call a) (Call b) → Sum (Call b) Unit
  | .inl _ => .inr ()
  | .inr y => .inl y

def claims (store : Loc → U256) (holders : List Address) : Nat :=
  (holders.map fun h => (owed { storage := store } h).toNat).sum

/-- Count the balance at each address only once. -/
def reserves (w : Evm.World) (a b : Address) : Nat :=
  (w.account a).balance.toNat + if a = b then 0 else (w.account b).balance.toNat

/-- Start at a common checkpoint reached from each deployment. Each
call targets one instance and respects the frame of the other. The two
sets of claims together fit the two reserves at every such checkpoint. -/
theorem covered {ca cb oa ob fa fb sa sb}
    {one : Certified contract ca oa fa sa} {two : Certified contract cb ob fb sb}
    {ua ub : Slot.Footprint} {wa wb : List U256}
    (l : Lifetime.Installation one.build ua a wa)
    (r : Lifetime.Installation two.build ub b wb)
    (distinct : a ≠ b)
    (initialL : l.first.observes a wa Solvent) (initialR : r.first.observes b wb Solvent)
    {start finish : Joint} {xs ys events}
    (left : (l.system (accountRules a Callbacks)).Run l.first xs start.fst)
    (right : (r.system (accountRules b Callbacks)).Run r.first ys start.snd)
    (run : ((l.system (accountRules a Callbacks)).sync (r.system (accountRules b Callbacks))
      Joint.fst Joint.snd first second).Run start events finish)
    (hs ks : List Address) (h : hs.Nodup) (k : ks.Nodup) :
    claims finish.left hs + claims finish.right ks ≤ reserves finish.world a b := by
  have p := l.account solvency initialL
  have q := r.account solvency initialR
  have both := (p.sync q Joint.fst Joint.snd first second).after
    ⟨p.holds rfl left, q.holds rfl right⟩ run
  rw [reserves, ite_eq_right distinct]
  exact Nat.add_le_add (both.1.holds hs h) (both.2.holds ks k)

end Pair

namespace Allowance

/-- A withdrawal can fill any part of a request, including zero. -/
def system (limit : Nat) : TransitionSystem Nat Nat where
  initial s := s = limit
  step s request t := t ≤ s ∧ s - t ≤ request

def paid (s _ t : Nat) : Nat := s - t

def total (spent : Nat) (event : Nat × Nat) : Nat := spent + event.2

/-- Recover actual spending from the states, even when the requests
alone cannot determine it. The contract need not store a running total. -/
theorem conserved {limit final : Nat} {requests : List Nat}
    (run : (system limit).Run limit requests final) :
    ∃ log, ((system limit).record paid).Run limit log final ∧
      log.map Prod.fst = requests ∧ final + log.foldl total 0 = limit := by
  have proof : (((system limit).record paid).track (fun _ => 0) total).Invariant
      (fun s => s.1 + s.2 = limit) := by
    constructor
    · rintro ⟨s, g⟩ ⟨start, seed⟩
      change s = limit at start
      change g = 0 at seed
      exact show s + g = limit by omega
    · rintro ⟨s, g⟩ ⟨request, actual⟩ ⟨t, next⟩ ⟨⟨⟨le, _⟩, measured⟩, tracked⟩ prior
      change t ≤ s at le
      change actual = s - t at measured
      change next = g + actual at tracked
      change s + g = limit at prior
      exact show t + next = limit by omega
  obtain ⟨log, logged, same⟩ := run.record paid
  exact ⟨log, logged, same, proof.history rfl logged⟩

end Allowance
end Tests.Transitions
