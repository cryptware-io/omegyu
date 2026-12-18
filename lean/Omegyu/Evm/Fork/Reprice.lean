import Omegyu.Evm.Fork.Spec

/-!
# Transport across base-price changes

Changing fixed charges preserves the instruction's other observations.
Preserving positivity suffices to reuse the old termination proof.
Revisions making a nonterminal instruction free need a new proof.
-/

namespace Omegyu.Evm

open Gas

structure Repricing where
  cost : Nat → Nat → Nat
  positive : ∀ byte old, 0 < old → 0 < cost byte old

def InstructionSpec.reprice (s : InstructionSpec) (r : Repricing) : InstructionSpec :=
  { s with
    format := fun f =>
      let (byte, width, inputs, base) := s.format f
      (byte, width, inputs, r.cost byte base)
    debit := fun w j f =>
      let (byte, _, _, base) := s.format f
      s.debit w j f - base + r.cost byte base }

def Gas.Instructions.reprice (i : Instructions) (r : Repricing) : Instructions :=
  { i with base := fun op => r.cost op.opcode.toNat (i.base op) }

namespace Implements

variable {i : Instructions} {s : InstructionSpec} {r : Repricing}
  {w : World} {j : Journal} {f : Frame}

private def prior (q : Quote w j f (i.reprice r)) : Quote w j f i :=
  ⟨q.ready, q.expansion⟩

theorem reprice (ok : Implements s i) (r : Repricing) :
    Implements (s.reprice r) (i.reprice r) where
  decoded f := by
    change _ = ((s.format f).1, (s.format f).2.1, (s.format f).2.2.1,
      r.cost (s.format f).1 (s.format f).2.2.2)
    rw [← ok.decoded f]
    rfl
  semantics := ok.semantics
  matchesSpec := by
    intro w j f q h
    have prev := ok.matchesSpec (prior q) h
    refine ⟨?_, prev.minimum, prev.action, ?_, prev.allocation, prev.memory, prev.stack⟩
    · change _ = s.debit w j f - (s.format f).2.2.2 +
        r.cost (s.format f).1 (s.format f).2.2.2
      rw [← prev.charge, ← ok.decoded f]
      let op := opcode f i
      change r.cost op.opcode.toNat (i.base op) + (prior q).terms.extra + (prior q).expansion.gas +
          (prior q).terms.action.stipend =
        i.base op + (prior q).terms.extra + (prior q).expansion.gas +
          (prior q).terms.action.stipend - i.base op + r.cost op.opcode.toNat (i.base op)
      omega
    · exact ⟨prev.journal.accounts, prev.journal.slots, prev.journal.refund,
        prev.journal.created, prev.journal.deletions⟩
  progress := by
    intro w j f q zero
    apply ok.progress (prior q)
    let op := opcode f i
    change r.cost op.opcode.toNat (i.base op) + (prior q).terms.extra + (prior q).expansion.gas = 0 at zero
    change i.base op + (prior q).terms.extra + (prior q).expansion.gas = 0
    have := r.positive op.opcode.toNat (i.base op)
    omega
  successors q := ok.successors (prior q)

end Implements

def Fork.reprice (fork : Fork) (r : Repricing) : Fork :=
  ⟨{ fork.version with instructions := fork.spec.reprice r },
    ⟨fork.isa.reprice r, fork.rules.checked.reprice r, fork.rules.intrinsic, fork.rules.intrinsic_eq⟩⟩

end Omegyu.Evm
