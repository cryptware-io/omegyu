import Omegyu.Evm.Prague.Fork

/-!
# Combining certified decoders

A decoder may choose between instruction families at each program
counter. A proof for one family only needs its own decode function.
The machine uses the combined decoder for both stepping and jumps.
-/

namespace Omegyu.Evm

open Gas

def InstructionSpec.dispatch (atPC : Frame → InstructionSpec) : InstructionSpec where
  format f := (atPC f).format f
  semantics f := (atPC f).semantics f
  height f := (atPC f).height f
  memory f := (atPC f).memory f
  debit w j f := (atPC f).debit w j f
  minimum w j f := (atPC f).minimum w j f
  action f := (atPC f).action f
  accounts w j f := (atPC f).accounts w j f
  slots w j f := (atPC f).slots w j f
  refund w j f := (atPC f).refund w j f

namespace Implements

variable {i : Instructions} {w : World} {j : Journal} {f : Frame} {d : Decoder}

private def localQuote (q : Quote w j f i) (eq : i.decode f.msg.code f.pc = d f.msg.code f.pc) :
    Quote w j f { i with decode := d } where
  ready := by
    change (d f.msg.code f.pc).takes ≤ _
    rw [← eq]
    exact q.ready
  expansion := {
    size := q.expansion.size
    gas := q.expansion.gas
    least := by
      change ∀ n, _ ↔ _ ∧ ∀ r ∈ f.requests d i.plan, _
      unfold Frame.requests
      rw [← eq]
      exact q.expansion.least
    paid := q.expansion.paid }

private theorem terms_eq (q : Quote w j f i) (eq : i.decode f.msg.code f.pc = d f.msg.code f.pc) :
    q.terms = (localQuote q eq).terms := by
  let cost (op : Op) (h : op.takes ≤ f.stack.length) :=
    i.dynamic op w f j fun k bound => f.stack[k]'(Nat.lt_of_lt_of_le bound h)
  have congruent (a b : Op) (e : a = b) (ha hb) : cost a ha = cost b hb := by
    subst b
    rfl
  exact congruent _ _ eq q.ready (localQuote q eq).ready

private theorem own_eq (q : Quote w j f i) (eq : i.decode f.msg.code f.pc = d f.msg.code f.pc) :
    q.own = (localQuote q eq).own := by
  unfold Quote.own opcode
  rw [terms_eq q eq, eq]
  rfl

/-- Local agreement suffices. A proof for one opcode need not
inspect the decoder used anywhere else in the program. -/
theorem dispatch (i : Instructions) (atPC : Frame → InstructionSpec) (branch : Frame → Decoder)
    (agree : ∀ f, i.decode f.msg.code f.pc = branch f f.msg.code f.pc)
    (ok : ∀ f, Implements (atPC f) { i with decode := branch f }) :
    Implements (.dispatch atPC) i where
  decoded f := by
    unfold opcode
    rw [agree f]
    exact (ok f).decoded f
  semantics f := by
    unfold step
    rw [agree f]
    exact (ok f).semantics f
  matchesSpec := by
    intro w j f q h
    have prev := (ok f).matchesSpec (localQuote q (agree f)) h
    refine ⟨?_, ?_, ?_, ?_, prev.allocation, prev.memory, prev.stack⟩
    · rw [Quote.upfront, own_eq q (agree f), terms_eq q (agree f)]
      exact prev.charge
    · rw [terms_eq q (agree f)]
      exact prev.minimum
    · rw [terms_eq q (agree f)]
      exact prev.action
    · rw [terms_eq q (agree f)]
      exact ⟨prev.journal.accounts, prev.journal.slots, prev.journal.refund,
          prev.journal.created, prev.journal.deletions⟩
  progress := by
    intro w j f q zero
    rw [own_eq q (agree f)] at zero
    exact (ok f).progress _ zero
  successors := by
    intro w j f q h
    exact (ok f).successors (localQuote q (agree f)) h

end Implements

namespace Prague

private def unavailable : InstructionSpec where
  format _ := (0xfe, 1, 0, 0)
  semantics _ := .halt (.failed .invalidInstruction)
  height f := f.stack.length
  memory := active
  debit _ _ _ := 0
  minimum _ _ _ := 0
  action _ := .plain
  accounts _ j _ a := a ∈ j.accounts
  slots _ j _ a k := (a,k) ∈ j.slots
  refund _ j _ := j.refund

private def reject : Decoder := fun _ _ => .invalid

private theorem rejected : Implements unavailable { Instructions.prague with decode := reject } where
  decoded _ := rfl
  semantics _ := rfl
  matchesSpec := by
    intro w j f q _
    have eq := q.expansion.paid
    have least : ∀ n, q.expansion.size ≤ n ↔ f.memory.bytes.size ≤ 32 * n := by
      intro n
      have atN : q.expansion.size ≤ n ↔ f.memory.bytes.size ≤ 32 * n ∧
          ∀ r ∈ ([] : List (Nat × Nat)), r.2 ≠ 0 → r.1 + r.2 ≤ 32 * n := q.expansion.least n
      simpa using atN
    have size : q.expansion.size = words f.memory.bytes.size := by
      have upper := least (words f.memory.bytes.size)
      have lower := (least _).mp (Nat.le_refl _)
      unfold words at *
      omega
    rw [size] at eq
    refine ⟨?_, rfl, rfl, ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, rfl, rfl, rfl⟩,
      size, trivial, trivial⟩
    change 0 + 0 + q.expansion.gas + 0 = 0
    omega
  progress _ _ := ⟨.failed .invalidInstruction, rfl⟩
  successors _ _ := trivial

/-- Deactivate any set of bytes. Beyond the end of code the implicit
STOP remains in force, even if the explicit STOP byte is disabled. -/
def restrict (enabled : UInt8 → Bool) : Fork :=
  let useCode (code : ByteArray) (pc : Nat) := if h : pc < code.size then enabled code[pc] else true
  let branch (code : ByteArray) (pc : Nat) := if useCode code pc then Op.decode else reject
  let spec (f : Frame) := if useCode f.msg.code f.pc then instructions else unavailable
  let isa := { Instructions.prague with decode := fun code pc => branch code pc code pc }
  let ok : Implements (.dispatch spec) isa := by
    apply Implements.dispatch isa spec (fun f => branch f.msg.code f.pc) (fun _ => rfl)
    intro f
    unfold branch spec
    split
    · exact certified
    · exact rejected
  ⟨{ version with instructions := .dispatch spec },
    ⟨isa, ok, rules.intrinsic, rules.intrinsic_eq⟩⟩

end Prague
end Omegyu.Evm
