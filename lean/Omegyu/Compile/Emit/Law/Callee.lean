import Omegyu.Compile.Emit.Spec
import Omegyu.Ir.Law.Storage
import Omegyu.Evm.Law.Like

/-!
# Calls on the machine

The storage of intermediate code is a function. A callee runs on a
finite world representing it, with enough steps to settle. Neither
choice matters to the caller, by `answer_like` and `Frame.run_mono`.
`machineCreate` uses the same principle after the parent resumes, so
even a failed creation includes its effect on the creator's nonce.

Mutations checked on copies:

| Change | Rejected at |
|---|---|
| Make `storageOf` reflexive, leaving other accounts' slots unconstrained | `Mirrors.same` |
| Keep the caller's old storage after success | `Mirrors.resumed` |
| Return the original machine for every zero payment | `Mirrors.transfer` |
| Restore the old machine whenever creation returns zero | `creating_machineCreate` |
| Ignore the salt or erase the constructor's revert data | `creating_machineCreate` |
-/

namespace Omegyu.Compile.Emit

open Omegyu.Evm

variable {self : Address} {m paid : Ir.Machine} {w sent : World}

theorem Mirrors.same (h : Mirrors self m w) (g : Mirrors self m sent) :
    World.Same w sent where
  present a := (Mirrors.present h a).trans (Mirrors.present g a).symm
  nonce a := (Mirrors.nonce h a).trans (Mirrors.nonce g a).symm
  code a := (Mirrors.code h a).trans (Mirrors.code g a).symm
  balance a := (Mirrors.balance h a).trans (Mirrors.balance g a).symm
  storage a k := by
    by_cases e : a = self
    · subst a; exact (Mirrors.storage h k).trans (Mirrors.storage g k).symm
    · exact (Mirrors.storageOf h a e k).trans (Mirrors.storageOf g a e k).symm
  transient a k := by
    by_cases e : a = self
    · subst a; exact (Mirrors.transient h k).trans (Mirrors.transient g k).symm
    · exact (Mirrors.transientOf h a e k).trans (Mirrors.transientOf g a e k).symm

private theorem pay_self (h : Mirrors self m w) (v : U256) :
    Mirrors self { m with balance := v }
      { w with accounts := w.accounts.insert self { w.account self with balance := v } } := by
  obtain ⟨storage, transient, balance, nonce, code, present, other, temp, logsOf, logs⟩ := h
  refine ⟨?_, transient, ?_, ?_, ?_, ?_, ?_, temp, logsOf, logs⟩
  · intro k
    simp only [World.sload, World.account_insert, ↓reduceIte]
    exact storage k
  · intro a
    rw [World.account_insert]
    by_cases e : self = a
    · subst a; simp [Ir.Machine.holds]
    · simp only [e, ↓reduceIte]
      simpa [Ir.Machine.holds, Ne.symm e] using balance a
  · intro a
    by_cases e : self = a <;> simp [World.account_insert, e, nonce]
  · intro a
    rw [World.account_insert]
    split
    · rename_i e; subst a; exact code self
    · exact code a
  · intro a
    by_cases e : self = a <;> simp [present, e]
  · intro a ha k
    simp only [World.sload, World.account_insert, Ne.symm ha, ↓reduceIte]
    exact other a ha k

private theorem credit_other {a : Address} (h : Mirrors self m w) (ne : a ≠ self) (v : U256) :
    Mirrors self { m with world := m.world.credit a v } (w.credit a v) := by
  obtain ⟨storage, transient, balance, nonce, code, present, other, temp, logsOf, logs⟩ := h
  refine ⟨?_, transient, ?_, ?_, ?_, ?_, ?_, temp, logsOf, logs⟩
  · intro k
    simp only [World.credit, World.sload, World.account_insert, ne, ↓reduceIte]
    exact storage k
  · intro b
    by_cases e : a = b
    · subst b; simp [World.credit, World.account_insert, balance, Ir.Machine.holds, ne]
    · simp [World.credit, World.account_insert, e, balance, Ir.Machine.holds]
  · intro b
    by_cases e : a = b <;> simp [World.credit, World.account_insert, e, nonce]
  · intro b
    by_cases e : a = b <;> simp [World.credit, World.account_insert, e, code]
  · intro b
    simp [World.credit, present, Bool.or_left_comm]
  · intro b hb k
    simp only [World.credit, World.sload, World.account_insert]
    split
    · exact other a ne k
    · exact other b hb k

theorem Mirrors.transfer {a : Address} {v : U256} (h : Mirrors self m w)
    (pay : m.pay self a v = some paid) (send : w.transfer self a v = some sent) :
    Mirrors self paid sent := by
  have held := Mirrors.balance h self
  simp only [Ir.Machine.holds, ↓reduceIte] at held
  simp only [World.transfer, held] at send
  simp only [Ir.Machine.pay] at pay
  split at send
  · contradiction
  · rename_i enough
    simp only [enough, ↓reduceIte] at pay
    cases send
    have debited := pay_self h (m.balance - v)
    split at pay
    · rename_i e
      subst a
      cases pay
      simp only [World.account_insert, ↓reduceIte, BitVec.sub_add_cancel]
      simpa only [World.account_insert, ↓reduceIte] using pay_self debited m.balance
    · cases pay
      exact credit_other debited (by assumption) v


theorem Mirrors.resumed {start a b : World} (h : Mirrors self paid sent)
    (g : Mirrors self paid start) (like : World.Like sent start.logs a b) :
    Mirrors self (Ir.Machine.resumed self paid start b) a := by
  obtain ⟨same, ⟨logs, left, right⟩, grows⟩ := like
  refine ⟨same.storage self, same.transient self, ?_, same.nonce, same.code, ?_,
    fun a _ => same.storage a, fun a _ => same.transient a, ?_, ?_⟩
  · intro x
    by_cases e : x = self <;> simp [Ir.Machine.holds, Ir.Machine.resumed, e, same.balance]
  · intro x
    by_cases e : x = self
    · subst x
      have exists' := grows self (by simp [Mirrors.present h])
      simp [exists']
    · simp [Ir.Machine.resumed, same.present, e]
  · simp only [Ir.Machine.resumed, left, right, Array.toList_append, List.filter_append,
      Mirrors.logsOf h, Mirrors.logsOf g]
  · have drop : b.logs.toList.drop start.logs.size = logs.toList := by
      rw [right, Array.toList_append, ← Array.length_toList (xs := start.logs),
        List.drop_left]
    simp [Ir.Machine.resumed, left, drop, List.filter_append, Mirrors.logs h]

private structure Run where
  start : World
  fuel : Nat
  outcome : Outcome
  after : World

private def Runs (budget : Option Nat) (self : Address) (block : Block) (callee : Message) (depth : Nat) (paid : Ir.Machine)
    (r : Run) : Prop :=
  Mirrors self paid r.start ∧
    settled budget block callee depth r.fuel r.start = .ok (r.outcome, r.after)

private def Run.result (r : Run) (self : Address) (paid : Ir.Machine) : Ir.Answer :=
  match r.outcome with
  | .returned data => .returned data (Ir.Machine.resumed self paid r.start r.after)
  | .reverted data => .reverted data
  | .failed _ => .reverted .empty

open Classical in
/-- The canonical answer. When no run settles on a representing world,
the emitter makes no demand. An empty account needs no world choice. -/
noncomputable def machineCall (block : Block) (msg : Message) (depth : Nat)
    (spec : Ir.CallSpec) (to : Address) (value : U256) (input : ByteArray) (paid : Ir.Machine) :
    Ir.Answer :=
  let budget := spec.gas.budget value
  let callee := calleeMessage msg paid.world spec.kind to value input
  if callDepth ≤ depth then .reverted .empty
  else if callee.code.size = 0 then
    match callee.noCode budget with
    | .returned out => .returned out paid
    | .reverted out => .reverted out
    | .failed _ => .reverted .empty
  else if h : ∃ r, Runs budget msg.self block callee depth paid r then
    (Classical.choose h).result msg.self paid
  else .reverted .empty


private theorem result_agrees {budget : Option Nat} {block : Block} {callee : Message} {depth fuel : Nat}
    {outcome : Outcome} {after : World} {r : Run}
    (h : Mirrors self paid sent)
    (ended : settled budget block callee depth fuel sent = .ok (outcome, after))
    (run : Runs budget self block callee depth paid r) :
    Answers self (r.result self paid) outcome after := by
  have first := settled_mono (Nat.le_max_left fuel r.fuel) ended
  have second := settled_mono (Nat.le_max_right fuel r.fuel) run.2
  unfold settled at first second
  obtain ⟨eq, like⟩ := answer_like (Mirrors.same h run.1) first second
  subst outcome
  unfold Run.result
  cases r.outcome
  · exact ⟨rfl, Mirrors.resumed h run.1 like⟩
  · exact rfl
  · exact rfl

/-- Use a specific settled execution after payment to justify the answer
chosen by the intermediate machine. The witnesses may use different
representations of the same accounts and different amounts of fuel. -/
theorem machineCall_answer {block : Block} {msg callee : Message} {depth fuel : Nat}
    {spec : Ir.CallSpec} {to : Address} {value : U256} {input : ByteArray}
    {o : Outcome} {after : World}
    (mir : Mirrors msg.self paid sent)
    (request : calleeMessage msg paid.world spec.kind to value input = callee)
    (below : depth < callDepth) (loaded : callee.code.size ≠ 0)
    (ended : settled (spec.gas.budget value) block callee depth fuel sent = .ok (o, after)) :
    Answers msg.self (machineCall block msg depth spec to value input paid) o after := by
  have runs : ∃ r, Runs (spec.gas.budget value) msg.self block callee depth paid r :=
    ⟨⟨sent, fuel, o, after⟩, mir, ended⟩
  simp only [machineCall]
  rw [request, ite_eq_right (Nat.not_le.mpr below), ite_eq_right loaded, dite_eq_left runs]
  exact result_agrees mir ended (Classical.choose_spec runs)

private structure Attempt where
  start : World
  fuel : Nat
  word : U256
  data : ByteArray
  after : World

private def Attempt.Settles (r : Attempt) (block : Block) (msg : Message) (depth : Nat)
    (value : U256) (init : ByteArray) (salt : Option U256) (m : Ir.Machine) : Prop :=
  Mirrors msg.self m r.start ∧
    (Effect.create msg { world := r.start } value init salt).reply block depth r.fuel =
      some (r.word, r.data, r.after)

open Classical in
/-- The parent sees a word, a return buffer and a new machine even
when the child fails. In particular a zero word does not imply that
the creator has its old nonce. As for calls, exhaustion is outside
the agreement required of intermediate code. -/
noncomputable def machineCreate (block : Block) (msg : Message) (depth : Nat)
    (value : U256) (init : ByteArray) (salt : Option U256) (m : Ir.Machine) :
    U256 × ByteArray × Ir.Machine :=
  if h : ∃ r : Attempt, r.Settles block msg depth value init salt m then
    let r := Classical.choose h
    (r.word, r.data, m.resumed msg.self r.start r.after)
  else (0, .empty, m)

/-- A settled creation agrees with the intermediate machine. The
constructor may run arbitrary code and call back into its creator. -/
theorem creating_machineCreate {block : Block} {msg child : Message} {depth fuel : Nat}
    {s : Scene} {value : U256} {init : ByteArray} {salt : Option U256}
    {resume : Outcome → World → U256 × Scene} {o : Outcome} {after : World}
    (h : Mirrors msg.self m s.world)
    (effect : Effect.create msg s value init salt = .invoke child w resume)
    (ended : settled none block child depth fuel w = .ok (o, after)) :
    let actual := resume o after
    let expected := machineCreate block msg depth value init salt m
    actual.1 = expected.1 ∧ actual.2.returndata = expected.2.1 ∧
      actual.2.memory = s.memory ∧ Mirrors msg.self expected.2.2 actual.2.world := by
  obtain ⟨memory, reply⟩ := create_reply effect ended
  have existsRun : ∃ r : Attempt, r.Settles block msg depth value init salt m :=
    ⟨⟨s.world, fuel, _, _, _⟩, h, reply⟩
  let r := Classical.choose existsRun
  have chosen : r.Settles block msg depth value init salt m := Classical.choose_spec existsRun
  have left := Effect.reply_mono (Nat.le_max_left fuel r.fuel) reply
  have right := Effect.reply_mono (Nat.le_max_right fuel r.fuel) chosen.2
  obtain ⟨word, data, like⟩ := create_reply_like (Mirrors.same h chosen.1) left right
  simp only [machineCreate, dite_eq_left existsRun]
  exact ⟨word, data, memory, Mirrors.resumed h chosen.1 like⟩

/-- No assumptions on the code of the callee or any nested call. -/
theorem calling_machineCall (block : Block) (msg : Message) (depth : Nat) {c : Ir.Context}
    (caller : c.call = machineCall block msg depth)
    (creator : c.create = machineCreate block msg depth) : CallsAgree c block msg depth := by
  constructor
  case create =>
    intro m s value init salt child w resume fuel o after h effect ended
    rw [creator]
    exact creating_machineCreate h effect ended
  intro m paid world sent kind gas to value input fuel h pay send
  have mir : Mirrors msg.self paid sent := by
    cases kind
    · exact Mirrors.transfer h pay send
    · cases pay; cases send; exact h
    · cases pay; cases send; exact h
  have code : paid.world.executable to = world.executable to := by
    apply World.executable_congr
    intro target
    rw [Mirrors.code h]
    cases kind
    · simp only [Ir.CallKind.noTransfer, Bool.false_eq_true, ↓reduceIte, Ir.Machine.pay] at pay
      split at pay
      · contradiction
      split at pay <;> cases pay <;> simp [World.credit, World.account_insert]
      split <;> simp_all
    · cases pay; rfl
    · cases pay; rfl
  let callee := calleeMessage msg world kind to value input
  have msgEq : calleeMessage msg paid.world kind to (if kind.noTransfer then 0 else value) input =
      callee := by
    cases kind <;> simp [callee, calleeMessage, code, Ir.CallKind.noTransfer]
  let budget := gas.budget (if kind.noTransfer then 0 else value)
  simp only [caller, Ir.CallSpec.budget]
  rw [show calleeMessage msg world kind to value input = callee from rfl]
  by_cases deep : callDepth ≤ depth
  · simp only [machineCall, deep, ↓reduceIte, answer]
    exact rfl
  by_cases empty : callee.code.size = 0
  · simp only [machineCall, msgEq, deep, empty, ↓reduceIte, answer]
    cases callee.noCode budget with
    | returned => exact ⟨rfl, mir⟩
    | reverted | failed => rfl
  cases ended : answer budget depth callee sent (fun _ =>
      Frame.run .unbounded fuel (depth + 1) sent (.enter block callee sent)) with
  | error => trivial
  | ok p =>
    obtain ⟨o, a⟩ := p
    exact machineCall_answer mir msgEq (Nat.lt_of_not_ge deep) empty ended

end Omegyu.Compile.Emit
