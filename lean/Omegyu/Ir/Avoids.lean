import Omegyu.Ir.Semantics

/-!
# Leaving the emitter's cells alone

`Emit` keeps words of its own in memory, which intermediate code does not
name: at `frame` the count of bytes allocated, and after it, below
`heapBase`, the variables it keeps off the stack.  Compiled code does what
the intermediate code does only if the code reads and writes none of those
bytes, which `Avoids` says of a run: with the cells guarded (`Cells`,
`Context.cells`), the run does not end by touching them.

An access touches the cells when the bytes it reads or writes meet them,
checked where it happens: a load or a store of a word, the word or byte
stored, the bytes a copy reads and writes, the bytes hashed, logged,
returned or reverted with, the input of a call, and the part of its output
copied to memory.  An access of no byte touches nothing, so a revert with
no data leaves the cells alone wherever it points.  An allocation, a
panic, a bubbled revert and a deployment access no memory of the code's
own; the words the emitter writes for them are its business.

The cells are guarded whatever the heap.  An allocated address is a word,
`heap` modulo `2 ^ 256`, so code that let the heap grow past `2 ^ 256`
would write at wrapped addresses; lowering, which allocates above the cells
and uses scratch below them, panics with `0x41` unless an allocation ends
by `2 ^ 64 - 1`, as Solidity does.  From a heap below `2 ^ 256`, where the
address is the heap, its code goes on after an allocation only with the
heap below `2 ^ 64 + 32`.

A pass that removes accesses does not keep what code does under a guard:
the code touched the cells where the pass's code goes on.  It keeps it up
to that (`Outcome.Refines`): its code ends as the code did, or the code
touched guarded cells.  That is enough for `Avoids` to pass from the code
to the code optimised (`Omegyu/Ir/Law/Avoids.lean`).
-/

namespace Omegyu.Ir

/-- Code leaves cells alone from a machine: run from it with the cells
guarded, outside any join point, loop or procedure, it does not touch
them. -/
def Avoids (cells : Cells) (c : Context) (code : Code) (m : Machine) : Prop :=
  code.run { c with cells := some cells } {} m ≠ .touched

/-- One outcome refines another under a guard: it is the same, or cells
are guarded and the other touched them. -/
def Outcome.Refines (guard : Option Cells) (o' o : Outcome) : Prop :=
  o' = o ∨ guard.isSome ∧ o = .touched

/-- What jumping to one target does refines what jumping to another does. -/
def Target.Refines (guard : Option Cells) (t' t : Target) : Prop :=
  ∀ args m, Outcome.Refines guard (t' args m) (t args m)

/-- What one routine does refines what another does, given code after it
whose run refines. -/
def Routine.Refines (guard : Option Cells) (r' r : Routine) : Prop :=
  ∀ args back' back, Target.Refines guard back' back →
    ∀ m, Outcome.Refines guard (r' args back' m) (r args back m)

/-- One scope refines another: the same variables, and join points, a loop,
procedures and an end of a procedure that refine. -/
structure Scope.Refines (guard : Option Cells) (s' s : Scope) : Prop where
  vars : s'.vars = s.vars
  joins : ∀ j, Target.Refines guard (s'.joins j) (s.joins j)
  next : Target.Refines guard s'.next s.next
  procs : ∀ p, Routine.Refines guard (s'.procs p) (s.procs p)
  back : Target.Refines guard s'.back s.back

/-- A scope whose procedures do no worse given code after them that does
no worse, as procedures that code declares do. -/
def Scope.Lawful (guard : Option Cells) (s : Scope) : Prop :=
  ∀ p, Routine.Refines guard (s.procs p) (s.procs p)

end Omegyu.Ir
