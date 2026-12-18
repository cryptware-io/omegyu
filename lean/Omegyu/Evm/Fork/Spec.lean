import Omegyu.Evm.Gas.Envelope

/-!
# Declarative hardfork rules

The version is the specification itself. Two revisions may share
whole components. There is no global registry or name-based dispatch.
An implementation must meet the selected specification on all inputs.
-/

namespace Omegyu.Evm

open Gas

/-- Observations fixed by a protocol revision, independent of the
executable decoder, operand representation and pricing algorithm. -/
structure InstructionSpec where
  /-- Canonical byte, width, input height and minimum charge. -/
  format : Frame → Nat × Nat × Nat × Nat
  semantics : Frame → Step
  height : Frame → Nat
  memory : Frame → Nat
  debit : World → Journal → Frame → Nat
  minimum : World → Journal → Frame → Nat
  action : Frame → Action
  accounts : World → Journal → Frame → Address → Prop
  slots : World → Journal → Frame → Address → U256 → Prop
  refund : World → Journal → Frame → Int

def InstructionSpec.affordable (s : InstructionSpec) (w : World) (j : Journal)
    (f : Frame) (g : Nat) : Prop :=
  s.debit w j f ≤ g ∧ s.minimum w j f ≤ g

/-- Admission and billing rules. A transaction must fund both the
intrinsic charge and the floor. Only intrinsic gas is spent on entry. -/
structure TransactionSpec where
  /-- Upper bound on a header's gas limit, independent of the
  permitted change from the parent block. -/
  maxBlockGas : Nat
  intrinsic : Envelope → Nat
  floor : Envelope → Nat
  refundQuotient : Nat
  positive : 0 < refundQuotient
  blobGas : Nat
  warmCoinbase : Bool

/-- System rules shared between root transactions and nested frames.
The native set is also the set of initially warm precompiles. -/
structure SystemRules where
  precompiles : List Address
  depositPerByte : Nat
  callDepth : Nat
  /-- Eligibility for deletion, including the self-beneficiary case. -/
  deletes : Journal → Address → Bool

structure Hardfork where
  instructions : InstructionSpec
  system : SystemRules
  transactions : TransactionSpec

structure Accesses (s : InstructionSpec) (w : World) (j : Journal) (f : Frame)
    (updated : Journal) : Prop where
  accounts : ∀ a, a ∈ updated.accounts ↔ s.accounts w j f a
  slots : ∀ a k, (a, k) ∈ updated.slots ↔ s.slots w j f a k
  refund : updated.refund = s.refund w j f
  created : updated.created = j.created
  deletions : updated.deletions = j.deletions

/-- Agreement on the actual price and access sets permits different
implementations and different proofs of minimal memory expansion. -/
structure Matches (s : InstructionSpec) {i : Instructions} {w : World} {j : Journal} {f : Frame}
    (q : Quote w j f i) : Prop where
  charge : q.upfront = s.debit w j f
  minimum : q.terms.minimum = s.minimum w j f
  action : q.terms.action = s.action f
  journal : Accesses s w j f q.terms.journal
  allocation : q.expansion.size = s.memory f
  memory : MemoryAfter (s.memory f) (s.semantics f)
  stack : Leaves (s.height f) (s.semantics f)

theorem Matches.admission {s : InstructionSpec} {i : Instructions} {w : World} {j : Journal}
    {f : Frame} {q : Quote w j f i} (ok : Matches s q) (g : Nat) :
    q.required ≤ g ↔ s.affordable w j f g := by
  rw [Quote.required, ok.minimum, ok.charge, InstructionSpec.affordable]
  omega

/-- Safety and refinement obligations for every decoded instruction.
Progress provides the strict decrease for recursion on available gas. -/
structure Implements (s : InstructionSpec) (i : Instructions) : Prop where
  decoded : ∀ f, let op := opcode f i
    (op.opcode.toNat, op.size, op.takes, i.base op) = s.format f
  semantics : ∀ f, step f limits i.decode i.plan = s.semantics f
  matchesSpec : ∀ {w j f} (q : Quote w j f i), Height f → Matches s q
  progress : ∀ {w j f} (q : Quote w j f i), q.own = 0 → ∃ o, s.semantics f = .halt o
  successors : ∀ {w j f} (q : Quote w j f i), Height f →
    Successors f q.expansion.gas (s.semantics f)

/-- The evaluator and optimizer use the same certified instruction
table. An alternative intrinsic-price calculator has the same obligation. -/
structure ForkRules (version : Hardfork) where
  instructions : Instructions
  checked : Implements version.instructions instructions
  intrinsic : Envelope → Nat
  intrinsic_eq : ∀ t, intrinsic t = version.transactions.intrinsic t

/-- Package a revision with its checked implementation for selection
at a compiler or execution entry point. -/
structure Fork where
  version : Hardfork
  rules : ForkRules version

namespace Fork

abbrev spec (fork : Fork) := fork.version.instructions
abbrev isa (fork : Fork) := fork.rules.instructions
abbrev system (fork : Fork) := fork.version.system
abbrev fees (fork : Fork) := fork.version.transactions

variable {fork : Fork} {w : World} {j : Journal} {f : Frame}

theorem arguments (fork : Fork) (f : Frame) :
    Ready f fork.isa ↔ (fork.spec.format f).2.2.1 ≤ f.stack.length := by
  rw [← fork.rules.checked.decoded f]

theorem instruction (fork : Fork) (q : Quote w j f fork.isa) (h : Height f) :
    Matches fork.spec q := fork.rules.checked.matchesSpec q h

theorem progress (q : Quote w j f fork.isa) (free : q.own = 0) :
    ∃ o, step f limits fork.isa.decode fork.isa.plan = .halt o := by
  rw [fork.rules.checked.semantics]
  exact fork.rules.checked.progress q free

theorem successors (q : Quote w j f fork.isa) (h : Height f) :
    Successors f q.expansion.gas (step f limits fork.isa.decode fork.isa.plan) := by
  rw [fork.rules.checked.semantics]
  exact fork.rules.checked.successors q h

end Fork
end Omegyu.Evm
