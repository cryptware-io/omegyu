import Omegyu.Evm.Asm.Semantics
import Omegyu.Compile.Assembly.Check.Sym

/-!
# A symbolic walk of assembly

The checker runs a stretch of assembly, an atom at a time
(`Omegyu/Evm/Asm/Semantics.lean`), on values it knows symbolically
(`Sym`), from a stack whose values it does not know: the stack where the
stretch starts.  The walk reads that stack only as deep as it must, so
`base` is how deep the stretch has read it, and the stack the walk has
reached is `top` above the values of the start from `base` down.

Moves of the stack and pure operations only build values.  Every other
operation is an effect, recorded in order with its operands, and what it
leaves is the effect's result.  A load from memory right after a store of a
word at the same offset is the word stored: no effect.  A jump, a
conditional jump and a halt end the stretch (`Ctrl`); `PC` and the end of
the code stop the walk.

The walk also records what the run depends on: how deep the stack is read
when each effect runs (`needs`), and, for each value of the start used as
a word, the number of effects before its first such use (`uses`).  A run
whose start holds too few values, or a label where a word is used, fails
or gets stuck there.
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Atom Label)

/-- An operation that is not pure, and its operands, the top first. -/
structure Effect where
  op : Op
  args : List Sym
  deriving DecidableEq, Repr, Inhabited

/-- How a stretch of assembly ends. -/
inductive Ctrl where
  /-- A jump to the target. -/
  | jump (target : Sym)
  /-- A conditional jump to the target, taken when the condition is not
  zero. -/
  | branch (target cond : Sym)
  /-- A halt with its operands, the top first. -/
  | halt (o : Op) (args : List Sym)
  deriving DecidableEq, Repr, Inhabited

/-- A walk of a stretch of assembly. -/
structure Side where
  /-- The atom to run next. -/
  pc : Nat
  /-- The values above those of the start, the top first. -/
  top : List Sym := []
  /-- The values of the start read: below `top` are those from `base` on. -/
  base : Nat := 0
  /-- The effects in the order they ran. -/
  effects : Array Effect := #[]
  /-- How deep the start was read when each effect ran. -/
  needs : Array Nat := #[]
  /-- Each value of the start used as a word, and the number of effects
  before its first such use. -/
  uses : List (Nat × Nat) := []
  deriving Inhabited

namespace Side

/-- The walk with at least `n` values above those of the start not read. -/
def fill (s : Side) (n : Nat) : Side :=
  let missing := n - s.top.length
  if missing = 0 then s
  else { s with top := s.top ++ (List.range' s.base missing).map .slot, base := s.base + missing }

/-- The top `n` values, taken off. -/
def take (s : Side) (n : Nat) : List Sym × Side :=
  let s := s.fill n
  (s.top.take n, { s with top := s.top.drop n })

/-- The walk with a value pushed. -/
def push (s : Side) (v : Sym) : Side := { s with top := v :: s.top }

/-- The walk after a value is used as a word, or `none` for a label, which
gets the run stuck. -/
def use (s : Side) : Sym → Option Side
  | .slot j =>
    if s.uses.any (·.1 == j) then some s
    else some { s with uses := (j, s.effects.size) :: s.uses }
  | .label _ => none
  | _ => some s

/-- The walk after values are used as words. -/
def useAll (s : Side) : List Sym → Option Side
  | [] => some s
  | v :: vs => (s.use v).bind (·.useAll vs)

/-- The walk at the next atom. -/
def next (s : Side) : Side := { s with pc := s.pc + 1 }

end Side

/-- What a step of the walk does. -/
inductive Move where
  | next (s : Side)
  /-- The stretch ends at the atom `s.pc`, its operands taken off. -/
  | ctrl (s : Side) (c : Ctrl)
  | fail (why : String)

/-- An effect: recorded, or a load of the word the last effect stored. -/
def effect (s : Side) (o : Op) (args : List Sym) : Side :=
  let forwarded := match o, args, s.effects.back? with
    | .mload, [a], some ⟨.mstore, [b, x]⟩ => if a == b then some x else none
    | _, _, _ => none
  match forwarded with
  | some x => (s.push x).next
  | none =>
    let k := s.effects.size
    let s := { s with effects := s.effects.push ⟨o, args⟩, needs := s.needs.push s.base }
    (if (stackEffect o).2 = 1 then s.push (.result k) else s).next

/-- Runs an operation of kind `.operation`. -/
def operate (s : Side) (o : Op) : Move :=
  match o with
  | .push _ v => .next (s.push (.word v)).next
  | .jumpdest => .next s.next
  | o =>
    let (args, s) := s.take o.takes
    match s.useAll args with
    | none => .fail s!"uses a label as a word at {s.pc}"
    | some s =>
      if halting o then .ctrl s (.halt o args)
      else if isPure o then
        match Sym.apply o args with
        | some v => .next (s.push v).next
        | none => .fail s!"pure operation of {args.length} operands"
      else .next (effect s o args)

/-- Runs the atom at the walk's counter. -/
def step (atoms : Array Atom) (s : Side) : Move :=
  match atoms[s.pc]? with
  | none => .fail s!"runs past the end at {s.pc}"
  | some (.label _) => .next s.next
  | some (.pushLabel l) => .next (s.push (.label l)).next
  | some (.pushEnd e) => .next (s.push (.codeEnd e)).next
  | some (.op o) =>
    match o.kind with
    | .jump =>
      match s.take 1 with
      | ([t], s) => .ctrl s (.jump t)
      | _ => .fail "jump"
    | .jumpi =>
      match s.take 2 with
      | ([t, c], s) =>
        match s.use c with
        | some s => .ctrl s (.branch t c)
        | none => .fail s!"branches on a label at {s.pc}"
      | _ => .fail "branch"
    | .counter => .fail s!"reads PC at {s.pc}"
    | .move =>
      match o with
      | .pop => .next (s.take 1).2.next
      | .dup n =>
        let s := s.fill (n.val + 1)
        match s.top[n.val]? with
        | some v => .next (s.push v).next
        | none => .fail "dup"
      | .swap n =>
        let s := s.fill (n.val + 2)
        match s.top with
        | top :: rest =>
          match rest[n.val]? with
          | some deep => .next { s with top := deep :: rest.set n.val top }.next
          | none => .fail "swap"
        | [] => .fail "swap"
      | _ => .fail "move"
    | .operation => operate s o

end Omegyu.Compile.Assembly.Check
