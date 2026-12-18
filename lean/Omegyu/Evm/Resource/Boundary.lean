import Omegyu.Evm.Resource.Replay
import Omegyu.Evm.Law.Reads
import Omegyu.Evm.Resource.Prague
import Omegyu.Evm.Prague.Semantics.Law

/-! # Facts about the four message-call continuations -/

namespace Omegyu.Evm.Gas.Replay

open Prague.Semantics

def lengthIndex : Op → Nat
  | .call | .callcode => 4
  | _ => 3

/-- The value used to price the call. A delegated frame can have a
nonzero CALLVALUE without receiving a payment. -/
def payment (op : Op) (stack : List U256) : U256 :=
  match op with
  | .call | .callcode => Prague.word stack 2
  | _ => 0

def payload (op : Op) (f : Frame) : ByteArray :=
  let i := lengthIndex op
  let (start, size) := Memory.range (Prague.word f.stack (i - 1)) (Prague.word f.stack i)
  f.memory.read start size

/-- The callee can change the caller's world only on a successful return.
The code address need not be the storage owner. -/
structure Boundary (f : Frame) (sub : Subcall) (a : Address)
    (op : Op := opcode f) : Prop where
  target : sub.msg.codeAddress = some a
  address : a = Address.ofWord (Prague.word f.stack 1)
  length : sub.msg.data.size = (Prague.word f.stack (lengthIndex op)).toNat
  loaded : sub.msg.code = f.world.executable a
  transaction : sub.msg.tx = f.msg.tx
  reverted : ∀ bs w u, sub.resume (.reverted bs) w = sub.resume (.reverted bs) u
  refused : ∀ w u, sub.resume (.failed .callDepth) w = sub.resume (.failed .callDepth) u
  data : sub.msg.data = payload op f
  owner : sub.msg.self = if op = .callcode ∨ op = .delegatecall then f.msg.self
    else Address.ofWord (Prague.word f.stack 1)
  caller : sub.msg.caller = if op = .delegatecall then f.msg.caller else f.msg.self
  origin : sub.msg.origin = f.msg.origin
  static : sub.msg.static = (op == .staticcall || f.msg.static)
  value : sub.msg.value = if op = .delegatecall then f.msg.value else payment op f.stack
  funded : (if op = .call then f.world.transfer f.msg.self a (payment op f.stack)
    else some f.world) = some sub.world
  budget : sub.budget = some (requestedGas (Prague.word f.stack 0) (payment op f.stack))

variable {f : Frame} {sub : Subcall} {a : Address}

theorem Boundary.size (h : Boundary f sub a) : sub.msg.data.size < 2^256 :=
  h.length ▸ (Prague.word f.stack (lengthIndex (opcode f))).isLt

private theorem length (m : Evm.Memory) (off n : U256) :
    (m.read (Evm.Memory.range off n).1 (Evm.Memory.range off n).2).size = n.toNat := by
  rw [Evm.Memory.read, slicePadded_size, Evm.Memory.range]
  split <;> first | rfl | subst n; rfl

theorem message_boundary (ordinary : Prague.Upper.consumes (opcode f))
    (after : Evm.step f limits = .call sub) :
    (∃ a, Boundary f sub a) ∧ Fork.prague.spec.action f =
      .call (Prague.word f.stack 0).toNat (decide (payment (opcode f) f.stack ≠ 0)) := by
  constructor
  · rw [agreement, instruction, ← decode] at after
    generalize decoded : opcode f = op at ordinary after ⊢
    cases op <;> cases ordinary
    all_goals simp only [effect, pop, fault] at after
    all_goals repeat' first | contradiction | split at after
    all_goals simp only [Prague.Semantics.message, pop, next, fault] at after
    all_goals repeat' first | contradiction | split at after
    all_goals
      cases after
      refine ⟨_, rfl, ?_, ?_, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
        ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
      all_goals simp_all only [payload, lengthIndex, payment, Prague.word, Memory.read_touch,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] <;>
        first | rfl | exact length ..
  · change Prague.request f = _
    rw [Prague.request, Prague.classOf, ← (Prague.decoded f).1]
    generalize opcode f = op at ordinary ⊢
    cases op <;> cases ordinary <;> rfl

/-- A reached child receives the exact stack request clipped after all
upfront charges. The value stipend is added after clipping. -/
theorem Call.forwarded {oracle : Oracle} {w u : World} {d g left : Nat} {j j' : Journal}
    {o : Outcome} (hit : Call oracle w d g j f sub o u j' left) :
    let available := g - Fork.prague.spec.debit w j f
    let requested := (Prague.word f.stack 0).toNat
    (∃ a, Boundary f sub a) ∧
      grant w j g f = min (available - available / 64) requested +
        if payment (opcode f) f.stack = 0 then 0 else 2300 := by
  obtain ⟨site, action⟩ := message_boundary hit.ordinary hit.step
  refine ⟨site, ?_⟩
  simp only [grant, Fork.grant, action, decide_eq_true_eq, ne_eq, ite_not]

theorem Boundary.rollback (site : Boundary f sub a) {n : Nat} (result : Exit n) :
    sub.resume result.visible (result.world sub.world) =
      sub.resume result.visible (result.world f.world) := by
  cases result with
  | returned => rfl
  | reverted | failed => exact site.reverted _ _ _

end Omegyu.Evm.Gas.Replay
