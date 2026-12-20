import Omegyu.Evm.Gas.Ledger.Law
import Omegyu.Evm.Prague.Fork

/-!
# Frame results and external boundaries

Only a successful frame can supply a new world and journal. A revert
can return data and unused gas. An exception can return neither.
-/

namespace Omegyu.Evm.Gas

inductive Failure where
  | instruction (fault : Fault)
  | outOfGas
  | collision
  | invalidCode
  | native
  deriving Repr, DecidableEq

inductive Exit : Nat → Type where
  | returned (data : ByteArray) (world : World) (journal : Journal) : Exit left
  | reverted (data : ByteArray) : Exit left
  | failed (why : Failure) : Exit 0

namespace Exit

/-- Only a gas failure can suppress an otherwise executable source call.
A revert or a static violation must be reproduced by the child itself. -/
def exhausted : Exit l → Bool
  | .failed .outOfGas => true
  | _ => false

def journal (fallback : Journal) : Exit l → Journal
  | .returned _ _ j => j
  | .reverted _ | .failed _ => fallback

def world (fallback : World) : Exit l → World
  | .returned _ w _ => w
  | .reverted _ | .failed _ => fallback

/-- Both a child exception and an empty revert leave a zero and no
return data in the caller. A depth refusal precedes entry altogether. -/
def visible : Exit l → Outcome
  | .returned bytes .. => .returned bytes
  | .reverted bytes => .reverted bytes
  | .failed _ => .reverted .empty

end Exit

structure Answer (gas start : Nat) where
  left : Nat
  result : Exit left
  ledger : Ledger gas left start

namespace Answer

variable {g n : Nat}

def failed (g : Nat) (why : Failure) : Answer g 0 :=
  ⟨0, .failed why, .fee (Nat.zero_le g)⟩

/-- Deposit is part of the constructor's budget, including nested
CREATE and CREATE2. Failure to deposit burns the remaining grant. -/
def deposit (out : Answer g 0) (fork : Fork := .prague) : Answer g 0 :=
  match out with
  | ⟨l, .returned code w j, b⟩ =>
    if code.size > 24576 ∨ code.data[0]? = some 0xef then
      ⟨0, .failed .invalidCode, b.finish (Nat.zero_le l)⟩
    else if code.size * fork.system.depositPerByte ≤ l then
      ⟨l - code.size * fork.system.depositPerByte, .returned code w j, b.finish (Nat.sub_le _ _)⟩
    else ⟨0, .failed .outOfGas, b.finish (Nat.zero_le l)⟩
  | ⟨l, .reverted data, b⟩ => ⟨l, .reverted data, b⟩
  | ⟨_, .failed why, b⟩ => ⟨0, .failed why, b⟩

theorem remaining (out : Answer g n) : out.left ≤ g := out.ledger.remaining

end Answer

/-- The full context supplied to a child. The journal already includes
the caller's access to the target. -/
structure Request (gas : Nat) (fork : Fork := .prague) where
  block : Block
  original : World
  depth : Nat
  msg : Message
  world : World
  journal : Journal

/-- A trusted external result is indexed by the actual grant. A
successful reply includes all committed effects, including warmth. -/
structure Reply (gas : Nat) where
  left : Nat
  result : Exit left
  remaining : left ≤ gas

def Reply.answer {g : Nat} (r : Reply g) (target : Address) : Answer g 0 :=
  ⟨r.left, r.result, .outside target r.remaining⟩

/-- Return none to run the child's bytes locally. A precompile has
no such bytes, so a missing native answer is reported to the user. -/
abbrev Oracle (fork : Fork := .prague) := {g : Nat} → Request g fork → Option (Reply g)

def simulate (fork : Fork := .prague) : Oracle fork := fun _ => none

def Request.native {fork : Fork} (r : Request g fork) : Bool :=
  match r.msg.codeAddress with
  | none => false
  | some a => decide (a ∈ fork.system.precompiles)

/-- An unanswered precompile is a missing premise, never an EVM fault. -/
structure Missing where
  target : Address
  gas : Nat
  input : ByteArray

/-- Eligibility for deletion also determines the treatment of a
transfer to the destroyed account itself. -/
def destroy (w : World) (j : Journal) (self target : Address) (fork : Fork := .prague) :
    World × Journal :=
  let acct := w.account self
  let cleared := { w with accounts := w.accounts.insert self { acct with balance := 0 } }
  let fresh := fork.system.deletes j self
  let moved := if self = target ∧ fresh then cleared else cleared.credit target acct.balance
  (moved, if fresh then { j with deletions := self :: j.deletions } else j)

/-- A refusal for depth, balance or nonce exhaustion has no child
execution. A collision reserves a nonce and consumes the full grant. -/
inductive Entry (g : Nat) (fork : Fork := .prague) where
  | refused
  | collision (journal : Journal)
  | run (request : Request g fork) (rollback : Journal)

def enter (gas : Nat) (original : World) (depth : Nat) (f : Frame) (j : Journal)
    (a : Action) (sub : Subcall) (fork : Fork := .prague) : Entry gas fork :=
  let run (initial rollback : Journal) :=
    Entry.run (fork := fork) ⟨f.block, original, depth + 1, sub.msg, sub.world, initial⟩ rollback
  if fork.system.callDepth ≤ depth then .refused
  else match a with
    | .create amount =>
      let target := sub.msg.self
      let warm := j.touch target
      match f.world.beginCreation f.msg.self target amount with
      | .refused rollback =>
        if (rollback.account f.msg.self).nonce = (f.world.account f.msg.self).nonce then .refused
        else .collision warm
      | .enter .. => run { warm with created := target :: warm.created } warm
    | _ => run j j

end Omegyu.Evm.Gas
