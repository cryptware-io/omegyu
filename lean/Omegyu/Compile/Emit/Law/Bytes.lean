import Omegyu.Compile.Emit.Law.Effect

/-!
# Memory outside the cells

What the walk's proofs of memory's operations share.  An access that
touches no guarded cell (`Cells.hit` false) reaches bytes outside the cells,
where the frame's memory and the machine's agree (`Base.read`).  The same
bytes written at the same offset in both keep that agreement and leave the
counter, the cells and those below the floor as they were (`Rel.rewrite`);
a read that only grows the memory leaves a word and the rest as it was
(`Rel.touched`).  An access of no byte, which the machine makes at offset 0
(`Memory.range`), reads and writes as one at any offset (`range_read`,
`range_write`).
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-! ## Bytes of memory -/

/-- No byte read. -/
theorem read_nothing (M M' : Ir.Memory) (o o' : Nat) : M.read o 0 = M'.read o' 0 := by
  apply ByteArray.ext
  apply Array.ext
  · simp [Ir.Memory.read]
  · intro j h _
    simp [Ir.Memory.read] at h

/-- No byte written. -/
theorem write_nothing (M : Ir.Memory) (o : Nat) {d : ByteArray} (h : d.size = 0) :
    M.write o d = M := by
  funext i
  simp only [Ir.Memory.write]
  rw [ite_eq_right (by omega)]

/-- An access as the machine places it reads as one from its offset. -/
theorem range_read (M : Ir.Memory) (a n : U256) :
    M.read (Memory.range a n).1 (Memory.range a n).2 = M.read a.toNat n.toNat := by
  unfold Memory.range
  split
  · rename_i zero
    subst zero
    exact read_nothing _ _ _ _
  · rfl

/-- An access as the machine places it writes as one at its offset. -/
theorem range_write (M : Ir.Memory) (a n : U256) (data : Nat → ByteArray)
    (size : ∀ k, (data k).size = k) :
    M.write (Memory.range a n).1 (data (Memory.range a n).2) = M.write a.toNat (data n.toNat) := by
  unfold Memory.range
  split
  · rename_i zero
    subst zero
    rw [show (0 : U256).toNat = 0 from rfl, write_nothing _ _ (size 0),
      write_nothing _ _ (size 0)]
  · rfl

/-- The machine's bytes of an access, as intermediate code reads memory. -/
theorem Memory.read_range (mem : Memory) (a n : U256) :
    mem.read (Memory.range a n).1 (Memory.range a n).2 = mem.view.read a.toNat n.toNat := by
  exact (Memory.read_view _ _ _).trans (range_read _ _ _)

/-- A write elsewhere leaves a word. -/
theorem loadWord_write_off (M : Ir.Memory) {o c : Nat} {d : ByteArray}
    (off : ∀ j < 32, ¬(o ≤ c + j ∧ c + j < o + d.size)) :
    (M.write o d).loadWord c = M.loadWord c := by
  unfold Ir.Memory.loadWord
  exact congrArg _ <| Ir.Memory.read_congr fun j hj => by
    simp only [Ir.Memory.write]
    rw [ite_eq_right (off j hj).elim]

namespace Setting

/-- The bytes of an access that touches no cell lie outside them. -/
theorem outside {E : Setting} (ok : E.Ok) {o n : Nat}
    (miss : Ir.Cells.hit E.c.cells o n = false)
    {j : Nat} (lt : j < n) : o + j < E.cert.frame ∨ E.cert.heapBase ≤ o + j := by
  rw [ok.guard] at miss
  have no : ¬(max o E.cert.frame < min (o + n) E.cert.heapBase) := of_decide_eq_false miss
  omega

/-- A write that touches no cell leaves the words within them. -/
theorem loadWord_write_guarded {E : Setting} (ok : E.Ok) (M : Ir.Memory) {o c : Nat}
    {d : ByteArray} (miss : Ir.Cells.hit E.c.cells o d.size = false) (lo : E.cert.frame ≤ c)
    (hi : c + 32 ≤ E.cert.heapBase) : (M.write o d).loadWord c = M.loadWord c := by
  apply loadWord_write_off
  intro j hj inside
  have := outside ok miss (j := c + j - o) (by omega)
  omega

/-- Bytes that touch no cell are read the same from the frame and from the
machine. -/
theorem Base.read {E : Setting} (ok : E.Ok) {f : Asm.Frame} {m : Ir.Machine} (base : E.Base f m)
    {o n : Nat} (miss : Ir.Cells.hit E.c.cells o n = false) :
    f.memory.view.read o n = m.memory.read o n :=
  Ir.Memory.read_congr fun _ hj => base.memory _ (outside ok miss hj)

end Setting

/-- A machine that keeps what the world mirrors. -/
theorem Mirrors.remachine {self : Address} {m m' : Ir.Machine} {w : World}
    (mir : Mirrors self m w) (storage : m'.storage = m.storage)
    (transient : m'.transient = m.transient) (balance : m'.balance = m.balance)
    (others : m'.world = m.world)
    (logs : m'.logs = m.logs) : Mirrors self m' w where
  storage := fun k => by rw [storage]; exact Mirrors.storage mir k
  transient := fun k => by rw [transient]; exact Mirrors.transient mir k
  balance := fun a => by
    simp only [Ir.Machine.holds, balance, others]
    exact Mirrors.balance mir a
  nonce a := by rw [others]; exact Mirrors.nonce mir a
  code a := by rw [others]; exact Mirrors.code mir a
  present a := by rw [others]; exact Mirrors.present mir a
  storageOf a ha k := by rw [others]; exact Mirrors.storageOf mir a ha k
  transientOf a ha k := by rw [others]; exact Mirrors.transientOf mir a ha k
  logsOf := by rw [others]; exact Mirrors.logsOf mir
  logs := by rw [logs]; have h := Mirrors.logs mir; exact h

namespace Setting

/-- The walk's state after the same bytes are written at the same offset,
touching no cell, in the frame's memory and the machine's. -/
theorem Rel.rewrite {E : Setting} (ok : E.Ok) {S : Sym} {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) (stack : List Entry) (pc : Nat)
    (below : ∀ e ∈ stack, e.Below S.table.size) {o : Nat} {d : ByteArray}
    (miss : Ir.Cells.hit E.c.cells o d.size = false) {f' : Asm.Frame}
    (view : f'.memory.view = f.memory.view.write o d) (returned : f'.returndata = f.returndata)
    (world : f'.world = f.world) (msg : f'.msg = f.msg) (block : f'.block = f.block)
    (pc' : f'.pc = pc) (stack' : f'.stack = stack.map (Entry.val ν back) ++ hidden.stack) :
    E.Rel { S with stack, pc } ν back hidden f' { m with memory := m.memory.write o d } vars where
  models := rel.models
  wf := rel.wf
  base :=
    { msg := msg.trans rel.base.msg, block := block.trans rel.base.block
      memory := fun a out => by
        rw [view]
        simp only [Ir.Memory.write]
        split
        · rfl
        · exact rel.base.memory a out
      heap := rel.base.heap
      returned := returned.trans rel.base.returned
      short := rel.base.short
      world := by
        rw [world]
        exact Mirrors.remachine rel.base.world rfl rfl rfl rfl rfl }
  pc := pc'
  stack := stack'
  floor := rel.floor
  under := rel.under.reframe fun c cell _ => by
    have := cell_bounds cell
    simp only [prog_cert] at this
    rw [view, loadWord_write_guarded ok _ miss (by omega) (by omega)]
  below := below
  vars := rel.vars
  counterBelow := rel.counterBelow
  counter := by
    rw [view, loadWord_write_guarded ok _ miss (Nat.le_refl _) ok.room]
    exact rel.counter
  heapBelow := rel.heapBelow
  heap := rel.heap
  cells := fun c n mem => by
    obtain ⟨cell, lt, held⟩ := rel.cells c n mem
    have := cell_bounds cell
    simp only [prog_cert] at this
    refine ⟨cell, lt, ?_⟩
    rw [view, loadWord_write_guarded ok _ miss (by omega) (by omega)]
    exact held

/-- An operation that leaves a word and only grows the memory. -/
theorem Rel.touched {E : Setting} {S : Sym} {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) {o : Op} {xs : List Nat} {rest : List Entry}
    (atom : E.program.atoms[f.pc]? = some (.op o)) (kind : o.kind = .operation)
    (stack : S.stack = xs.map .word ++ rest)
    (args : operands? o.takes f.stack =
      some ((xs.map ν).map .word, rest.map (Entry.val ν back) ++ hidden.stack))
    {x : U256} {rs : List (Nat × Nat)} {mem : Memory} (view : mem.view = f.memory.view)
    (plan : o.plan f.msg f.block f.toScene (xs.map ν) =
      .reach rs fun _ => .next [x] { f.toScene with memory := mem }) :
    ∃ f', Asm.step .unbounded E.program f = .next f' ∧
      E.Rel { S with table := S.table.atom.1, stack := .word S.table.size :: rest, pc := S.pc + 1 }
        (upd ν S.table.size x) back hidden f' m vars := by
  have step := step_operate atom kind args (words_word _) plan
  refine ⟨_, step, ?_⟩
  have st := Table.atom_step rel.models rel.wf x
  have restBelow : ∀ e ∈ rest, e.Below S.table.size := fun e mem =>
    rel.below e (by rw [stack]; exact List.mem_append_right _ mem)
  exact rel.pushWord st.ext st.lt rest restBelow view rfl rfl rfl rfl (by rw [rel.pc])
    (by simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        rw [st.value])

/-- The word an operation left, bound to a variable: the walk goes on from
the state that binds it, as intermediate code with the variable set. -/
theorem Rel.bound {E : Setting} {S : Sym} {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars} {rest : List Entry}
    {x : U256} (v : Ir.Var)
    (rel : E.Rel { S with table := S.table.atom.1, stack := .word S.table.size :: rest }
      (upd ν S.table.size x) back hidden f m vars) :
    E.Rel
      (({ S with table := S.table.atom.1, stack := .word S.table.size :: rest } : Sym).bind v
        S.table.size)
      (upd ν S.table.size x) back hidden f m (vars.set v x) := by
  have lt : S.table.size < S.table.atom.1.size := by rw [Table.atom_size]; omega
  refine rel.revars rfl ?_
  have := VarsOk.bind (E := E) (v := v) rel.vars lt
  rwa [upd_self] at this

end Setting

end Omegyu.Compile.Emit.Check
