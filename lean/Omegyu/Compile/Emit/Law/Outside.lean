import Omegyu.Compile.Emit.Law.Effect

/-!
# Accesses that touch no cell

An access of memory that touches no guarded cell (`Ir.Cells.hit`) reaches
bytes outside `E.guard` only (`apart_of_miss`), where `Base.memory` relates
the frame's memory to the machine's: such bytes read the same in both
(`Base.read_miss`), and the same bytes written to both keep what the walk
knows of the cells (`Rel.recall`, which also takes the world, the data
returned and the machine after a call).  The machine reads an access's
range (`Memory.range`) as intermediate code reads memory (`read_range_view`).
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-- Bytes read from a range are bytes read from the memory's view. -/
theorem read_range_view (M : Memory) (a n : U256) :
    M.read (Memory.range a n).1 (Memory.range a n).2 = M.view.read a.toNat n.toNat := by
  rw [Memory.read_view]
  unfold Memory.range
  split
  · rename_i zero
    subst zero
    simp [Ir.Memory.read]
  · rfl

namespace Setting

/-- The bytes of an access that touches no cell lie outside the cells. -/
theorem apart_of_miss {E : Setting} (ok : E.Ok) {o n : Nat}
    (miss : Ir.Cells.hit E.c.cells o n = false) {j : Nat} (lt : j < n) :
    o + j < E.cert.frame ∨ E.cert.heapBase ≤ o + j := by
  rw [ok.guard] at miss
  have no : ¬(max o E.cert.frame < min (o + n) E.cert.heapBase) := of_decide_eq_false miss
  omega

/-- A write that touches no cell leaves the bytes of the cells. -/
theorem unwritten {E : Setting} (ok : E.Ok) (M : Ir.Memory) {o : Nat} {d : ByteArray}
    (miss : Ir.Cells.hit E.c.cells o d.size = false) {i : Nat} (lo : E.cert.frame ≤ i)
    (hi : i < E.cert.heapBase) : M.write o d i = M i := by
  simp only [Ir.Memory.write]
  rw [ite_eq_right]
  intro inside
  have := apart_of_miss ok miss (j := i - o) (by omega)
  omega

/-- A write that touches no cell leaves the words within the cells. -/
theorem unwritten_word {E : Setting} (ok : E.Ok) (M : Ir.Memory) {o : Nat} {d : ByteArray}
    (miss : Ir.Cells.hit E.c.cells o d.size = false) {c : Nat} (lo : E.cert.frame ≤ c)
    (hi : c + 32 ≤ E.cert.heapBase) : (M.write o d).loadWord c = M.loadWord c := by
  unfold Ir.Memory.loadWord
  exact congrArg _ <| Ir.Memory.read_congr fun j hj => unwritten ok M miss (by omega) (by omega)

/-- Bytes that touch no cell read the same in the frame and the machine. -/
theorem Base.read_miss {E : Setting} (ok : E.Ok) {f : Asm.Frame} {m : Ir.Machine}
    (base : E.Base f m) {o n : Nat} (miss : Ir.Cells.hit E.c.cells o n = false) :
    f.memory.view.read o n = m.memory.read o n :=
  Ir.Memory.read_congr fun _ hj => base.memory _ (apart_of_miss ok miss hj)

/-- The walk's state after an operation that leaves the bytes of memory and
changes the world, which a machine with the same memory mirrors. -/
theorem Rel.rescene {E : Setting} {S : Sym} {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) (stack : List Entry) (pc : Nat)
    (below : ∀ e ∈ stack, e.Below S.table.size) {f' : Asm.Frame} {m' : Ir.Machine}
    (view : f'.memory.view = f.memory.view) (returned : f'.returndata = f.returndata)
    (msg : f'.msg = f.msg) (block : f'.block = f.block) (pc' : f'.pc = pc)
    (stack' : f'.stack = stack.map (Entry.val ν back) ++ hidden.stack)
    (mmemory : m'.memory = m.memory) (mheap : m'.heap = m.heap)
    (mreturned : m'.returned = m.returned) (world : Mirrors E.msg.self m' f'.world) :
    E.Rel { S with stack, pc } ν back hidden f' m' vars where
  models := rel.models
  wf := rel.wf
  base :=
    { msg := msg.trans rel.base.msg, block := block.trans rel.base.block
      memory := by rw [view, mmemory]; exact rel.base.memory
      heap := by rw [mheap]; exact rel.base.heap
      returned := by rw [returned, mreturned]; exact rel.base.returned
      short := by rw [mreturned]; exact rel.base.short
      world := world }
  pc := pc'
  stack := stack'
  floor := rel.floor
  under := rel.under.reframe fun _ _ _ => by rw [view]
  below := below
  vars := rel.vars
  counterBelow := rel.counterBelow
  counter := by rw [view]; exact rel.counter
  heapBelow := rel.heapBelow
  heap := by rw [mheap]; exact rel.heap
  cells := by rw [view]; exact rel.cells

/-- The walk's state after the same bytes, touching no cell, are written at
the same offset of the frame's memory and of the machine's, with the data
returned, the world and the machine otherwise as a call leaves them. -/
theorem Rel.recall {E : Setting} (ok : E.Ok) {S : Sym} {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) (stack : List Entry) (pc : Nat)
    (below : ∀ e ∈ stack, e.Below S.table.size) {o : Nat} {d : ByteArray}
    (miss : Ir.Cells.hit E.c.cells o d.size = false) {f' : Asm.Frame} {m' : Ir.Machine}
    (view : f'.memory.view = f.memory.view.write o d) (mmemory : m'.memory = m.memory.write o d)
    (msg : f'.msg = f.msg) (block : f'.block = f.block) (pc' : f'.pc = pc)
    (stack' : f'.stack = stack.map (Entry.val ν back) ++ hidden.stack)
    (mheap : m'.heap = m.heap) (returned : f'.returndata = m'.returned)
    (short : m'.returned.size < 2 ^ 256) (world : Mirrors E.msg.self m' f'.world) :
    E.Rel { S with stack, pc } ν back hidden f' m' vars where
  models := rel.models
  wf := rel.wf
  base :=
    { msg := msg.trans rel.base.msg, block := block.trans rel.base.block
      memory := fun a out => by
        rw [view, mmemory]
        simp only [Ir.Memory.write]
        split
        · rfl
        · exact rel.base.memory a out
      heap := by rw [mheap]; exact rel.base.heap
      returned := returned
      short := short
      world := world }
  pc := pc'
  stack := stack'
  floor := rel.floor
  under := rel.under.reframe fun o' cell _ => by
    have := cell_bounds cell
    simp only [prog_cert] at this
    rw [view]
    exact unwritten_word ok _ miss (by omega) this.2.1
  below := below
  vars := rel.vars
  counterBelow := rel.counterBelow
  counter := by
    rw [view, unwritten_word ok _ miss (Nat.le_refl _) ok.room]
    exact rel.counter
  heapBelow := rel.heapBelow
  heap := by rw [mheap]; exact rel.heap
  cells := fun o' n mem => by
    obtain ⟨cell, lt, held⟩ := rel.cells o' n mem
    have := cell_bounds cell
    simp only [prog_cert] at this
    refine ⟨cell, lt, ?_⟩
    rw [view, unwritten_word ok _ miss (by omega) this.2.1]
    exact held

end Setting

end Omegyu.Compile.Emit.Check
