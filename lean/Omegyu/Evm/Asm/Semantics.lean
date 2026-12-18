import Omegyu.Evm.Asm
import Omegyu.Evm.Machine

/-!
# What assembly means

A small-step meaning of assembly in which a label is a label, not a
number.  The stack holds words and labels, and only a jump reads a label,
by going to the instruction that defines it; every other instruction reads
words.  Code that computes with a label, jumps to a word, reads the counter
with `PC` or runs past its end is stuck: its meaning is undefined there, and
`none` is all a run of it says.

Each instruction of assembly stands for the machine instructions it is laid
out as (`Instr.atoms`): a `call` pushes its return label and its entry and
jumps, a `leave` jumps.  An atom runs as the machine runs its bytes, with the
machine's own functions: `Op.plan` for an operation, `Op.move` for a move of
the stack, the same limits, and the machine for the calls it makes.  So a
run of assembly takes the steps of the run of its bytes, and
`Omegyu/Evm/Law/Assemble.lean` shows that bytes that decode back to it run
as it does.
-/

namespace Omegyu.Evm

/-- A machine instruction as assembly writes it: an operation, a `JUMPDEST`
that a label names, or a push of a label's position or of the end of the
code plus some bytes. -/
inductive Atom where
  | op (op : Op)
  | label (label : Label)
  | pushLabel (label : Label)
  | pushEnd (extra : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The machine instructions an instruction of assembly is laid out as. -/
def Instr.atoms : Instr → List Atom
  | .op o => [.op o]
  | .label l => [.label l]
  | .pushLabel l => [.pushLabel l]
  | .pushEnd extra => [.pushEnd extra]
  | .call entry back _ _ => [.pushLabel back, .pushLabel entry, .op .jump]
  | .leave => [.op .jump]

namespace Asm

/-- A value of the stack: a word, or a label, which only a jump reads. -/
inductive Val where
  | word (w : U256)
  | label (l : Label)
  deriving DecidableEq, Repr, Inhabited

/-- The words values are, unless one is a label. -/
def Val.words : List Val → Option (List U256)
  | [] => some []
  | .word w :: rest => (words rest).map (w :: ·)
  | .label _ :: _ => none

/-- Assembly to run: its atoms, and where the code they are laid out as
ends, which a push of the end adds to. -/
structure Program where
  atoms : List Atom
  codeEnd : Nat

/-- The program of assembly laid out as code that ends at `codeEnd`. -/
def Program.ofCode (code : Array Instr) (codeEnd : Nat) : Program :=
  { atoms := code.toList.flatMap Instr.atoms, codeEnd }

/-- The atom that defines a label: the first. -/
def Program.target (p : Program) (l : Label) : Option Nat :=
  p.atoms.findIdx? (· == .label l)

/-- A running frame of assembly: the machine's, with the index of the next
atom for its counter and labels on its stack. -/
structure Frame extends Scene where
  msg : Message
  block : Block
  pc : Nat := 0
  stack : List Val := []
  deriving Inhabited

/-- One atom's effect, as `Evm.Step`; `stuck` where the meaning is
undefined. -/
inductive Step where
  | next (frame : Frame)
  | halt (outcome : Outcome)
  | call (budget : Option Nat) (msg : Message) (world : World) (resume : Outcome → World → Frame)
  | stuck

namespace Frame

/-- Goes on to the next atom in a scene with a stack, unless the stack is
over the limit. -/
def advance (limits : Limits) (f : Frame) (scene : Scene) (stack : List Val) : Step :=
  if limits.overflows stack.length then .halt (.failed .stackOverflow)
  else .next { f with toScene := scene, pc := f.pc + 1, stack }

/-- Jumps to the atom that defines a label, the stack left as `rest`. -/
def jump (p : Program) (f : Frame) (target : Val) (rest : List Val) : Step :=
  match target with
  | .label l =>
    match p.target l with
    | some pc => .next { f with pc, stack := rest }
    | none => .stuck
  | .word _ => .stuck

/-- Runs an operation on the words it takes, as the machine runs it. -/
def operate (limits : Limits) (f : Frame) (op : Op) : Step :=
  match operands? op.takes f.stack with
  | none => .halt (.failed .stackUnderflow)
  | some (args, rest) =>
    match Val.words args with
    | none => .stuck
    | some words =>
      match limits.perform (op.plan f.msg f.block f.toScene words) with
      | .next leaves scene => f.advance limits scene (leaves.map .word ++ rest)
      | .halt outcome => .halt outcome
      | .invoke msg world resume =>
        .call (op.budget words) msg world fun outcome world =>
          let (word, scene) := resume outcome world
          { f with toScene := scene, pc := f.pc + 1, stack := .word word :: rest }

end Frame

/-- Runs the atom at the counter. -/
def step (limits : Limits) (p : Program) (f : Frame) : Step :=
  match p.atoms[f.pc]? with
  | none => .stuck
  | some (.label _) => f.operate limits .jumpdest
  | some (.pushLabel l) => f.advance limits f.toScene (.label l :: f.stack)
  | some (.pushEnd extra) =>
    f.advance limits f.toScene (.word (BitVec.ofNat 256 (p.codeEnd + extra)) :: f.stack)
  | some (.op op) =>
    match op.kind with
    | .jump =>
      match f.stack with
      | target :: rest => f.jump p target rest
      | [] => .halt (.failed .stackUnderflow)
    | .jumpi =>
      match f.stack with
      | target :: .word condition :: rest =>
        if condition = 0 then .next { f with pc := f.pc + 1, stack := rest }
        else f.jump p target rest
      | _ :: .label _ :: _ => .stuck
      | _ => .halt (.failed .stackUnderflow)
    | .counter => .stuck
    | .move =>
      match op.move f.stack with
      | some stack => f.advance limits f.toScene stack
      | none => .halt (.failed .stackUnderflow)
    | .operation => f.operate limits op

/-- Runs a frame of assembly `depth` calls deep for at most `fuel` steps, as
`Frame.run` runs bytes; the calls it makes run on the machine.  `none` when
it gets stuck. -/
def run (limits : Limits) (p : Program) : Nat → Nat → World → Frame → Option Result
  | 0, _, start, _ => some ⟨.failed .outOfSteps, start⟩
  | fuel + 1, depth, start, f =>
    match step limits p f with
    | .stuck => none
    | .next f => run limits p fuel depth start f
    | .halt (.returned data) => some ⟨.returned data, f.world⟩
    | .halt outcome => some ⟨outcome, start⟩
    | .call budget msg world resume =>
      let callee _ := Evm.Frame.run limits fuel (depth + 1) world (.enter f.block msg world)
      match answer budget depth msg world callee with
      | .ok (outcome, world) => run limits p fuel depth start (resume outcome world)
      | .error result => some ⟨result.outcome, start⟩

/-- Runs a message whose code is assembly laid out to end at `codeEnd`, as
`execute` runs its bytes. -/
def execute (code : Array Instr) (codeEnd fuel : Nat) (block : Block) (msg : Message)
    (world : World) (limits : Limits := .machine) : Option Result :=
  if msg.code.size = 0 then some ⟨msg.noCode none, world⟩
  else run limits (.ofCode code codeEnd) fuel 0 world { msg, block, world }

end Asm
end Omegyu.Evm
