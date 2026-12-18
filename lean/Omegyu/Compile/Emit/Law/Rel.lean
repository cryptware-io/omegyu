import Omegyu.Compile.Emit.Spec
import Omegyu.Compile.Emit.Law.Compute
import Omegyu.Evm.Asm.Law

/-!
# What the walk knows of a run

The proof of `check` relates a run of the assembly to a run of the
intermediate code, both from where the walk is.  `Setting` fixes what does
not change along the run: the code and its certificate, the call and how
deep it is, the world the call started in, and intermediate code's context
with the emitter's cells guarded.

A frame of the assembly is `Good` for an outcome of the intermediate code
when, for any number of steps, it runs to an end that `Ends` allows; `Sim`
allows besides that the intermediate code touched the guarded cells, which
`Ir.Avoids` excludes at the top.  A frame `Reaches` another when it runs to
it, so that it is good for every outcome the other is good for.

`Rel` is what the walk's state `S` says of a frame and of intermediate
code's machine and variables, under the words `ν` of its table's nodes:
the counter, the stack the code owns over the words under it, the cells
below the floor, which keep the words the procedure's invoker left there
(both `Hidden`), the variables, the counter of bytes allocated at `frame`,
the heap of intermediate code as its distance from `heapBase`, the cells
known, and,
whatever the walk knows, the same memory outside the cells, the same data
returned and a world that the machine mirrors (`Base`).

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `Prog.distinct` holds of every program | `target_eq` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-- What stays the same along a run of checked code: the code, its
certificate and where it ends, the block, the message and how deep the call
is, the world it started in, and intermediate code's context with the
emitter's cells guarded. -/
structure Setting where
  code : Array Instr
  cert : Certificate
  codeEnd : Nat
  block : Block
  msg : Message
  depth : Nat
  start : World
  c : Ir.Context

namespace Setting

def prog (E : Setting) : Prog := Prog.of E.code E.cert

def program (E : Setting) : Asm.Program := .ofCode E.code E.codeEnd

def facts (E : Setting) : Facts := ⟨E.msg, E.block, E.codeEnd⟩

def deployed (E : Setting) : ByteArray := deployedBytes E.cert E.codeEnd E.msg

/-- The cells the context guards: from the counter's word to the heap. -/
def guard (E : Setting) : Ir.Cells := ⟨E.cert.frame, E.cert.heapBase⟩

/-- What the proof assumes of a setting: the context reads the call's
facts and guards the cells, the labels are defined once and the counter's
word lies below the heap.  That calls end as the context says is asked
where code calls (`walk_call`). -/
structure Ok (E : Setting) : Prop where
  facts : E.facts.Matches E.cert.runtimeSize E.c
  guard : E.c.cells = some E.guard
  distinct : E.prog.distinct = true
  room : E.cert.frame + 32 ≤ E.cert.heapBase
  runtimeSize : E.cert.runtimeSize < 2 ^ 256

/-- A frame runs, for any number of steps, to an end that `Ends` allows for
the outcome. -/
def Good (E : Setting) (f : Asm.Frame) (o : Ir.Outcome) : Prop :=
  ∀ fuel, ∃ r, Asm.run .unbounded E.program fuel E.depth E.start f = some r ∧
    Ends E.msg.self E.msg.static E.start E.deployed o r

/-- A frame is good for the outcome, or the outcome touched the cells. -/
def Sim (E : Setting) (f : Asm.Frame) (o : Ir.Outcome) : Prop := o = .touched ∨ E.Good f o

/-- A frame runs on to another. -/
def Reaches (E : Setting) (f f' : Asm.Frame) : Prop := ∀ o, E.Good f' o → E.Good f o

theorem Reaches.refl (E : Setting) (f : Asm.Frame) : E.Reaches f f := fun _ g => g

theorem Reaches.trans {E : Setting} {f f' f'' : Asm.Frame} (a : E.Reaches f f')
    (b : E.Reaches f' f'') : E.Reaches f f'' :=
  fun o g => a o (b o g)

theorem Reaches.step {E : Setting} {f f' : Asm.Frame}
    (h : Asm.step .unbounded E.program f = .next f') : E.Reaches f f' := by
  intro o good fuel
  cases fuel with
  | zero => exact ⟨_, rfl, .inl rfl⟩
  | succ fuel =>
    obtain ⟨r, runs, ends⟩ := good fuel
    exact ⟨r, by simp only [Asm.run, h]; exact runs, ends⟩

theorem Reaches.sim {E : Setting} {f f' : Asm.Frame} (r : E.Reaches f f') {o : Ir.Outcome}
    (s : E.Sim f' o) : E.Sim f o :=
  s.imp id (r o)

/-- A frame whose atom halts with a return is good for an outcome its end
agrees with. -/
theorem Good.returned {E : Setting} {f : Asm.Frame} {data : ByteArray} {o : Ir.Outcome}
    (h : Asm.step .unbounded E.program f = .halt (.returned data))
    (ends : Ends E.msg.self E.msg.static E.start E.deployed o ⟨.returned data, f.world⟩) :
    E.Good f o := by
  intro fuel
  cases fuel with
  | zero => exact ⟨_, rfl, .inl rfl⟩
  | succ fuel => exact ⟨_, by simp only [Asm.run, h], ends⟩

/-- A frame whose atom halts otherwise is good for an outcome its end, in
the world the call started in, agrees with. -/
theorem Good.halted {E : Setting} {f : Asm.Frame} {out : Outcome} {o : Ir.Outcome}
    (h : Asm.step .unbounded E.program f = .halt out) (not : ∀ data, out ≠ .returned data)
    (ends : Ends E.msg.self E.msg.static E.start E.deployed o ⟨out, E.start⟩) :
    E.Good f o := by
  intro fuel
  cases fuel with
  | zero => exact ⟨_, rfl, .inl rfl⟩
  | succ fuel =>
    refine ⟨_, ?_, ends⟩
    simp only [Asm.run, h]

/-- What a frame and intermediate code's machine share, whatever the walk
knows: the call, the memory outside the cells, the data the last call
returned, fewer than `2 ^ 256` bytes as every end of a call on the machine
carries (`Evm.answer_short`), and the world. -/
structure Base (E : Setting) (f : Asm.Frame) (m : Ir.Machine) : Prop where
  msg : f.msg = E.msg
  block : f.block = E.block
  memory : ∀ a, (a < E.cert.frame ∨ E.cert.heapBase ≤ a) → f.memory.view a = m.memory a
  heap : E.cert.heapBase ≤ m.heap
  returned : f.returndata = m.returned
  short : m.returned.size < 2 ^ 256
  world : Mirrors E.msg.self m f.world

end Setting

/-- The value an entry stands for under `ν`; `.back` is the label `back`. -/
def Entry.val (ν : Nat → U256) (back : Label) : Entry → Asm.Val
  | .word n => .word (ν n)
  | .label l => .label l
  | .back => .label back

/-- The node an entry names, if it is a word, is below `n`. -/
def Entry.Below (n : Nat) : Entry → Prop
  | .word i => i < n
  | _ => True

/-- What the code at a point does not own: the words of the stack under its
own, and the cells below `floor`, which keep the words `words`. -/
structure Hidden where
  stack : List Asm.Val
  floor : Nat
  words : Nat → U256

namespace Setting

/-- The cells below the floor of what the code does not own keep their
words. -/
def Under (E : Setting) (hidden : Hidden) (f : Asm.Frame) : Prop :=
  ∀ o, E.prog.cell o = true → o < hidden.floor → f.memory.view.loadWord o = hidden.words o

/-- The cells below the floor keep their words in a frame whose cells
below it read as another's. -/
theorem Under.reframe {E : Setting} {hidden : Hidden} {f f' : Asm.Frame} (under : E.Under hidden f)
    (same : ∀ o, E.prog.cell o = true → o < hidden.floor →
      f'.memory.view.loadWord o = f.memory.view.loadWord o) : E.Under hidden f' :=
  fun o cell lt => (same o cell lt).trans (under o cell lt)

/-- What the walk's state `S` says of a frame, intermediate code's machine and
its variables, under the words `ν`, in a procedure that returns to `back`,
over what the code does not own, `hidden`: its stack under the code's, and
its cells below a floor no lower than the walk's. -/
structure Rel (E : Setting) (S : Sym) (ν : Nat → U256) (back : Label) (hidden : Hidden)
    (f : Asm.Frame) (m : Ir.Machine) (vars : Ir.Vars) : Prop where
  models : S.table.Models E.facts ν
  wf : S.table.WF
  base : E.Base f m
  pc : f.pc = S.pc
  stack : f.stack = S.stack.map (Entry.val ν back) ++ hidden.stack
  floor : hidden.floor ≤ S.floor
  under : E.Under hidden f
  below : ∀ e ∈ S.stack, e.Below S.table.size
  vars : ∀ v n, S.vars.get? v = some n → n < S.table.size ∧ vars v = ν n
  counterBelow : S.counter < S.table.size
  counter : f.memory.view.loadWord E.cert.frame = ν S.counter
  heapBelow : S.heap < S.table.size
  heap : ν S.heap = BitVec.ofNat 256 (m.heap - E.cert.heapBase)
  cells : ∀ o n, (o, n) ∈ S.cells →
    E.prog.cell o = true ∧ n < S.table.size ∧ f.memory.view.loadWord o = ν n

/-- The walk's state with a table that extends its own. -/
theorem Rel.retable {E : Setting} {S : Sym} {ν ν' : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars} {t : Table}
    (rel : E.Rel S ν back hidden f m vars) (ext : Table.Ext E.facts S.table ν t ν') :
    E.Rel { S with table := t } ν' back hidden f m vars where
  models := ext.models
  wf := ext.wf
  base := rel.base
  pc := rel.pc
  stack := by
    rw [rel.stack]
    congr 1
    apply List.map_congr_left
    intro e mem
    cases e with
    | word n => simp only [Entry.val, ext.value (rel.below _ mem)]
    | _ => rfl
  floor := rel.floor
  under := rel.under
  below := fun e mem => by
    have := rel.below e mem
    have := ext.grows
    cases e <;> simp only [Entry.Below] at * <;> first | trivial | omega
  vars := fun v n get => by
    obtain ⟨lt, value⟩ := rel.vars v n get
    exact ⟨Nat.lt_of_lt_of_le lt ext.grows, value.trans (ext.value lt).symm⟩
  counterBelow := Nat.lt_of_lt_of_le rel.counterBelow ext.grows
  counter := rel.counter.trans (ext.value rel.counterBelow).symm
  heapBelow := Nat.lt_of_lt_of_le rel.heapBelow ext.grows
  heap := (ext.value rel.heapBelow).trans rel.heap
  cells := fun o n mem => by
    obtain ⟨cell, lt, value⟩ := rel.cells o n mem
    exact ⟨cell, Nat.lt_of_lt_of_le lt ext.grows, value.trans (ext.value lt).symm⟩

/-! ## The atoms of the program -/

theorem prog_atoms (E : Setting) (i : Nat) : E.prog.atoms[i]? = E.program.atoms[i]? := by
  simp [prog, program, Prog.of, Asm.Program.ofCode]

/-- A label the walk finds is where the program jumps to. -/
theorem target_eq {E : Setting} (ok : E.Ok) {l : Label} {i : Nat} (h : E.prog.target l = some i) :
    E.program.target l = some i := by
  have atom : E.prog.atoms[i]? = some (.label l) := by
    unfold Prog.target at h
    split at h
    · split at h
      · rename_i found
        cases h
        simpa using found
      · cases h
    · cases h
  have lt : i < E.program.atoms.length := by
    have := prog_atoms E i
    rw [atom] at this
    exact (List.getElem?_eq_some_iff.mp this.symm).1
  unfold Asm.Program.target
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨lt, ?_, ?_⟩
  · have := prog_atoms E i
    rw [atom, List.getElem?_eq_getElem lt] at this
    simp [← Option.some.inj this]
  · intro j hj same
    simp only [beq_iff_eq] at same
    have get : E.prog.atoms[j]? = some (.label l) := by
      rw [prog_atoms, List.getElem?_eq_getElem (by omega), same]
    -- Each label is defined once: at the atom `target` finds.
    have once := ok.distinct
    simp only [Prog.distinct, Array.all_eq_true] at once
    have jlt : j < E.prog.atoms.size := (Array.getElem?_eq_some_iff.mp get).1
    have := once j (by simpa using jlt)
    simp only [Array.getElem_zipIdx, Array.getElem?_eq_getElem jlt] at this get
    simp only [Option.some.injEq] at get
    simp only [get, h, Option.some.injEq, beq_iff_eq] at this
    omega

end Setting
end Omegyu.Compile.Emit.Check
