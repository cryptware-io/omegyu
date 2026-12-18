import Omegyu.Evm.Resource.Stack.Image
import Omegyu.Evm.Resource.Stack.Plan

/-!
# Reachability over bytecode

Jump targets must be certified destinations in the executable prefix.
Unknown conditions require both branches. We check the height of each
fall-through stack before admitting the successor.
-/

namespace Omegyu.Evm.Gas.Stack

structure Image.Holds (image : Image) (f : Frame) : Prop where
  decode : ∀ pc, pc + (image.read pc).size ≤ image.size →
    Op.decode f.msg.code pc = image.read pc
  dest : ∀ pc, image.marked pc = true → f.jumpdests.getD pc false = true

structure State where
  input : Input
  pc : Nat := 0
  values : Values := []
  reply : Nat := 0
  deriving Repr, Inhabited

structure Holds (image : Image) (x : State) (f : Frame) : Prop where
  code : image.Holds f
  args : x.input.Holds f.msg
  pc : f.pc = x.pc
  stack : Related f.returndata.size x.values f.stack
  limit : f.returndata.size ≤ x.reply

def State.upper (x : State) (i : Nat) : Nat := (get x.values i).upper

def State.cost (x : State) (op : Op) : Estimate :=
  Prague.Upper.estimate op x.values.length x.upper

def go (x : State) : Option (List State) :=
  if x.values.length ≤ 1024 then some [x] else none

def target (image : Image) (v : Value) (x : State) : Option State :=
  match v with
  | .const addr => if image.marked addr.toNat then some { x with pc := addr.toNat }
    else none
  | _ => none

def branch (image : Image) (v cond : Value) (x : State) : Option (List State) :=
  if cond.upper = 0 then some [x]
  else (target image v x).map fun y => if 0 < cond.lower then [y] else [x, y]

def continueAt (x : State) (limit : Nat) : Change → Option (List State)
  | .done _ => some []
  | .skip => go x
  | .push v => go { x with values := v :: x.values }
  | .invoke => go { x with values := .any :: x.values.map Value.expire, reply := limit }

/-- The reply limit is obtained from the instruction's own child grant.
It applies to success and revert, regardless of the requested copy size. -/
def flow (image : Image) (limit : Nat) (x : State) (op : Op) : Option (List State) :=
  let next := { x with pc := x.pc + op.size }
  match op.kind with
  | .jump => (target image (get x.values 0) { x with values := x.values.drop 1 }).map (fun y => [y])
  | .jumpi => branch image (get x.values 0) (get x.values 1)
      { x with pc := x.pc + 1, values := x.values.drop 2 }
  | .counter => go { next with values := .const (BitVec.ofNat 256 x.pc) :: x.values }
  | .move => (op.move x.values).bind fun vs => go { next with values := vs }
  | .operation => (change x.input x.reply x.values op).bind
      (continueAt { next with values := x.values.drop op.takes } limit)

structure Allowance where
  spent : Nat
  output : Nat
  deriving Repr

abbrev Tariff := Op → Values → Nat → Allowance

def inspect (image : Image) (bound : Tariff) (x : State) :
    Option (Estimate × List State) := do
  let op := image.read x.pc
  guard (x.pc + op.size ≤ image.size ∧ op.takes ≤ x.values.length)
  let price := x.cost op
  let grant ← price.calls
  let cap := bound op x.values grant
  let next ← flow image cap.output x op
  return ({ price with calls := some cap.spent }, next)

def Reached (image : Image) (next : List State) (f : Frame) : Prop :=
  ∃ x ∈ next, Holds image x f

inductive Sound (image : Image) (next : List State) (op : Op) (limit : Nat) : Step → Prop where
  | returned (data) (kind : terminal op = some .returned) : Sound image next op limit (.halt (.returned data))
  | reverted (data) (kind : terminal op = some .reverted) : Sound image next op limit (.halt (.reverted data))
  | advance {t} (ok : ∀ gas, Reached image next (observe op gas t)) :
      Sound image next op limit (.next t)
  | invoke {sub : Subcall} (asked : Prague.Upper.consumes op)
      (ok : ∀ o w, o.outputSize ≤ limit → Reached image next (sub.resume o w)) :
      Sound image next op limit (.call sub)

end Omegyu.Evm.Gas.Stack
