import Omegyu.Compile.Emit.Law.Rel

/-!
# The atoms the walk runs as it goes

`internal_sound`: an atom that `internal` runs, a push, a move of the
stack, a pure operation or an access to the emitter's cells, steps the
assembly to a frame that the walk's next state describes, under words that
extend the table's.  `advance_sound`, `follow_sound` and `settle_sound` lift
it to the runs of atoms and jumps the walk takes between effects.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `Prog.cell` accepts offsets off the cells' 32-byte grid | `cell_bounds` |
| `handling` reads `MSTORE8` as a store to a cell | `handling_store` |
| `loadCell` reads a cell not known as the counter | `loadCell_sound` |
| `advance` skips the atom after a label | `advance_sound` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-! ## Stacks the code owns -/

theorem operands_map {α β : Type} (g : α → β) {k : Nat} {l args rest : List α} (h : List β)
    (op : operands? k l = some (args, rest)) :
    operands? k (l.map g ++ h) = some (args.map g, rest.map g ++ h) := by
  unfold operands? at op ⊢
  split at op
  · rename_i le
    cases op
    simp only [show k ≤ (l.map g ++ h).length by simp; omega, ↓reduceIte]
    simp [List.take_append_of_le_length, List.drop_append_of_le_length, le, List.map_take,
      List.map_drop]
  · cases op

theorem words_val (ν : Nat → U256) (back : Label) :
    ∀ {es : List Entry} {ns : List Nat}, words es = some ns →
      Asm.Val.words (es.map (Entry.val ν back)) = some (ns.map ν)
  | [], ns, h => by simp [words] at h; subst h; rfl
  | .word n :: es, ns, h => by
    simp only [words, Option.map_eq_some_iff] at h
    obtain ⟨ns', h', rfl⟩ := h
    simp [Entry.val, Asm.Val.words, words_val ν back h']
  | .label _ :: _, _, h => by simp [words] at h
  | .back :: _, _, h => by simp [words] at h

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = .error e := rfl

/-- A bind that ends well: both parts did. -/
theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem operands_parts {α : Type} {k : Nat} {l args rest : List α}
    (op : operands? k l = some (args, rest)) : args ++ rest = l ∧ args.length = k := by
  unfold operands? at op
  split at op
  · cases op
    exact ⟨List.take_append_drop _ _, by simp; omega⟩
  · cases op

theorem words_mem : ∀ {es : List Entry} {ns : List Nat}, words es = some ns →
    ns.length = es.length ∧ ∀ n ∈ ns, Entry.word n ∈ es
  | [], ns, h => by simp [words] at h; subst h; simp
  | .word n :: es, ns, h => by
    simp only [words, Option.map_eq_some_iff] at h
    obtain ⟨ns', h', rfl⟩ := h
    obtain ⟨len, mem⟩ := words_mem h'
    refine ⟨by simp [len], ?_⟩
    intro k memk
    rcases List.mem_cons.mp memk with rfl | memk
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem k memk)
  | .label _ :: _, _, h => by simp [words] at h
  | .back :: _, _, h => by simp [words] at h

theorem handling_push {o : Op} {v : U256} (h : handling o = .push v) : ∃ k, o = .push k v := by
  cases o
  case push k v' => cases h; exact ⟨k, rfl⟩
  all_goals cases h

theorem handling_move {o : Op} (h : handling o = .move) :
    o = .pop ∨ (∃ n, o = .dup n) ∨ ∃ n, o = .swap n := by
  cases o
  case pop => exact .inl rfl
  case dup n => exact .inr (.inl ⟨n, rfl⟩)
  case swap n => exact .inr (.inr ⟨n, rfl⟩)
  all_goals cases h

theorem handling_load {o : Op} (h : handling o = .load) : o = .mload := by
  cases o <;> first | rfl | cases h

theorem handling_store {o : Op} (h : handling o = .store) : o = .mstore := by
  cases o <;> first | rfl | cases h

theorem handling_pure {o : Op} (h : handling o = .pure) :
    pureOp o = true ∧ o.kind = .operation := by
  cases o <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- A move of the stack keeps words of the stack. -/
theorem move_mem {α : Type} {o : Op} (kind : o = .pop ∨ (∃ n, o = .dup n) ∨
      ∃ n, o = .swap n) {l l' : List α} (mv : o.move l = some l') : ∀ x ∈ l', x ∈ l := by
  intro x mem
  rcases kind with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · cases l with
    | nil => cases mv
    | cons y rest => cases mv; exact List.mem_cons_of_mem _ mem
  · change l[n.val]?.map (· :: l) = some l' at mv
    cases get : l[n.val]? with
    | none => rw [get] at mv; cases mv
    | some y =>
      rw [get] at mv
      cases mv
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_of_getElem? get
      · exact mem
  · cases l with
    | nil => cases mv
    | cons top rest =>
      change rest[n.val]?.map (fun deep => deep :: rest.set n.val top) = some l' at mv
      cases get : rest[n.val]? with
      | none => rw [get] at mv; cases mv
      | some y =>
        rw [get] at mv
        cases mv
        rcases List.mem_cons.mp mem with rfl | mem
        · exact List.mem_cons_of_mem _ (List.mem_of_getElem? get)
        · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
          · exact List.mem_cons_of_mem _ mem
          · exact List.mem_cons_self

/-- A move of the words the code owns moves them over the others. -/
theorem move_map {α β : Type} (g : α → β) {o : Op} (kind : o = .pop ∨ (∃ n, o = .dup n) ∨
      ∃ n, o = .swap n) {l l' : List α} (h : List β) (mv : o.move l = some l') :
    o.move (l.map g ++ h) = some (l'.map g ++ h) := by
  rcases kind with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · cases l with
    | nil => cases mv
    | cons x rest => cases mv; rfl
  · change l[n.val]?.map (· :: l) = some l' at mv
    change (l.map g ++ h)[n.val]?.map (· :: (l.map g ++ h)) = some (l'.map g ++ h)
    cases get : l[n.val]? with
    | none => rw [get] at mv; cases mv
    | some x =>
      rw [get] at mv
      cases mv
      have lt : n.val < l.length := (List.getElem?_eq_some_iff.mp get).1
      rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map, get]
      rfl
  · cases l with
    | nil => cases mv
    | cons top rest =>
      change rest[n.val]?.map (fun deep => deep :: rest.set n.val top) = some l' at mv
      change (rest.map g ++ h)[n.val]?.map
        (fun deep => deep :: (rest.map g ++ h).set n.val (g top)) = some (l'.map g ++ h)
      cases get : rest[n.val]? with
      | none => rw [get] at mv; cases mv
      | some x =>
        rw [get] at mv
        cases mv
        have lt : n.val < rest.length := (List.getElem?_eq_some_iff.mp get).1
        rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map, get,
          List.set_append_left _ _ (by simpa using lt), ← List.map_set]
        rfl

/-! ## Steps of the assembly -/

theorem advance_unbounded (f : Asm.Frame) (scene : Scene) (stack : List Asm.Val) :
    f.advance .unbounded scene stack = .next { f with toScene := scene, pc := f.pc + 1, stack } :=
  rfl

theorem perform_reach (e : Unit → Effect) : Limits.unbounded.perform (.reach [] e) = e () := rfl

theorem perform_unbounded (rs : List (Nat × Nat)) (e : Unit → Effect) :
    Limits.unbounded.perform (.reach rs e) = e () := by
  simp [Limits.perform, Limits.allows, Limits.unbounded]

namespace Setting

theorem program_atom {E : Setting} {S : Sym} {f : Asm.Frame} (pc : f.pc = S.pc) {a : Atom}
    (get : E.prog.atoms[S.pc]? = some a) : E.program.atoms[f.pc]? = some a := by
  rw [pc, ← Setting.prog_atoms]; exact get

/-- The walk's state after a move of the stack or a push, the memory read
as it was. -/
theorem Rel.moved {E : Setting} {S : Sym} {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) (stack : List Entry) (pc : Nat)
    (below : ∀ e ∈ stack, e.Below S.table.size) {f' : Asm.Frame}
    (view : f'.memory.view = f.memory.view) (returned : f'.returndata = f.returndata)
    (world : f'.world = f.world) (msg : f'.msg = f.msg) (block : f'.block = f.block)
    (pc' : f'.pc = pc) (stack' : f'.stack = stack.map (Entry.val ν back) ++ hidden.stack) :
    E.Rel { S with stack, pc } ν back hidden f' m vars where
  models := rel.models
  wf := rel.wf
  base :=
    { msg := msg.trans rel.base.msg, block := block.trans rel.base.block
      memory := by rw [view]; exact rel.base.memory
      heap := rel.base.heap
      returned := returned.trans rel.base.returned
      short := rel.base.short
      world := by rw [world]; exact rel.base.world }
  pc := pc'
  stack := stack'
  floor := rel.floor
  under := rel.under.reframe fun _ _ _ => by rw [view]
  below := below
  vars := rel.vars
  counterBelow := rel.counterBelow
  counter := by rw [view]; exact rel.counter
  heapBelow := rel.heapBelow
  heap := rel.heap
  cells := by rw [view]; exact rel.cells

end Setting

/-- An atom that runs an operation on words and goes on. -/
theorem step_operate {P : Asm.Program} {f : Asm.Frame} {o : Op}
    (atom : P.atoms[f.pc]? = some (.op o)) (kind : o.kind = .operation) {vs rest : List Asm.Val}
    (args : operands? o.takes f.stack = some (vs, rest)) {ws : List U256}
    (words : Asm.Val.words vs = some ws) {rs : List (Nat × Nat)} {leaves : List U256}
    {scene : Scene}
    (plan : o.plan f.msg f.block f.toScene ws = .reach rs fun _ => .next leaves scene) :
    Asm.step .unbounded P f =
      .next { f with toScene := scene, pc := f.pc + 1, stack := leaves.map .word ++ rest } := by
  simp only [Asm.step, atom, kind, Asm.Frame.operate, args, words, plan, perform_unbounded,
    advance_unbounded]

/-- An atom that moves the stack. -/
theorem step_move {P : Asm.Program} {f : Asm.Frame} {o : Op}
    (atom : P.atoms[f.pc]? = some (.op o)) (kind : o.kind = .move) {stack : List Asm.Val}
    (mv : o.move f.stack = some stack) :
    Asm.step .unbounded P f = .next { f with toScene := f.toScene, pc := f.pc + 1, stack } := by
  simp only [Asm.step, atom, kind, mv, advance_unbounded]

/-- A label's atom, a `JUMPDEST`, goes on. -/
theorem step_label {P : Asm.Program} {f : Asm.Frame} {l : Label}
    (atom : P.atoms[f.pc]? = some (.label l)) :
    Asm.step .unbounded P f = .next { f with pc := f.pc + 1 } := by
  simp only [Asm.step, atom]
  rfl

theorem lookup_mem {k v : Nat} : ∀ {l : List (Nat × Nat)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by cases h
  | (a, b) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i eq
      cases h
      simp only [beq_iff_eq] at eq
      simp [eq]
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- A cell of the walk lies within the guarded cells, past the counter. -/
theorem cell_bounds {p : Prog} {o : Nat} (h : p.cell o = true) :
    p.cert.frame + 32 ≤ o ∧ o + 32 ≤ p.cert.heapBase ∧ (o - p.cert.frame) % 32 = 0 := by
  simp only [Prog.cell, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Two cells are the same or apart. -/
theorem cells_apart {p : Prog} {o w : Nat} (ho : p.cell o = true) (hw : p.cell w = true)
    (ne : o ≠ w) : o + 32 ≤ w ∨ w + 32 ≤ o := by
  have := cell_bounds ho
  have := cell_bounds hw
  omega

theorem mload_plan (msg : Message) (block : Block) (s : Scene) (a : U256) :
    Op.mload.plan msg block s [a] =
      .reach [(a.toNat, 32)] fun _ =>
        .next [s.memory.view.loadWord a.toNat] { s with memory := s.memory.touch a.toNat 32 } := by
  simp only [Op.plan, Memory.range, Memory.read_view, Ir.Memory.loadWord]
  rfl

theorem mstore_plan (msg : Message) (block : Block) (s : Scene) (a v : U256) :
    Op.mstore.plan msg block s [a, v] =
      .reach [(a.toNat, 32)] fun _ =>
        .next [] { s with memory := s.memory.write a.toNat v.toBytes } := by
  simp only [Op.plan, Memory.range]
  rfl

namespace Setting

theorem prog_cert (E : Setting) : E.prog.cert = E.cert := rfl

/-- An `MLOAD` of the counter or of a cell. -/
theorem loadCell_sound {E : Setting} {S S' : Sym} (h : loadCell E.prog S = some S')
    {ν : Nat → U256} {back : Label} {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine}
    {vars : Ir.Vars} (rel : E.Rel S ν back hidden f m vars)
    (atom : E.program.atoms[f.pc]? = some (.op .mload)) :
    ∃ ν' f', Asm.step .unbounded E.program f = .next f' ∧
      E.Rel { S' with pc := S'.pc + 1 } ν' back hidden f' m vars ∧
      Table.Ext E.facts S.table ν S'.table ν' ∧ S'.vars = S.vars ∧ S'.heap = S.heap := by
  unfold loadCell at h
  split at h
  · rename_i a rest shape
    have av : f.stack = .word (ν a) :: (rest.map (Entry.val ν back) ++ hidden.stack) := by
      rw [rel.stack, shape]; rfl
    have aBelow : a < S.table.size := by
      have := rel.below (.word a) (by rw [shape]; simp)
      exact this
    have restBelow : ∀ e ∈ rest, e.Below S.table.size := fun e mem =>
      rel.below e (by rw [shape]; simp [mem])
    split at h
    · rename_i w lit
      have value : ν a = w := Table.literal_value rel.models lit
      -- The word the machine loads: the memory's at `w`.
      have step := step_operate (o := .mload) (vs := [.word (ν a)])
        (rest := rest.map (Entry.val ν back) ++ hidden.stack) atom rfl (by rw [av]; rfl) rfl
        (mload_plan f.msg f.block f.toScene (ν a))
      have touched : (f.memory.touch (ν a).toNat 32).view = f.memory.view :=
        Memory.view_touch _ _ _
      split at h
      · rename_i frame
        rw [prog_cert] at frame
        cases h
        refine ⟨ν, _, step, ?_, Table.Ext.refl rel.models rel.wf, rfl, rfl⟩
        refine rel.moved (.word S.counter :: rest) (S.pc + 1) ?_ touched rfl rfl rfl rfl
          (by rw [← rel.pc]) ?_
        · intro e mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact rel.counterBelow
          · exact restBelow e mem
        · simp only [Entry.val, List.map, List.cons_append, value, frame]
          rw [rel.counter]; rfl
      · split at h
        · rename_i cell
          split at h
          · rename_i n found
            cases h
            have mem : (w.toNat, n) ∈ S.cells := lookup_mem found
            obtain ⟨_, nBelow, held⟩ := rel.cells _ _ mem
            refine ⟨ν, _, step, ?_, Table.Ext.refl rel.models rel.wf, rfl, rfl⟩
            refine rel.moved (.word n :: rest) (S.pc + 1) ?_ touched rfl rfl rfl rfl
              (by rw [← rel.pc]) ?_
            · intro e mem
              rcases List.mem_cons.mp mem with rfl | mem
              · exact nBelow
              · exact restBelow e mem
            · simp only [Entry.val, List.map, List.cons_append, value]
              rw [held]; rfl
          · cases h
            have st := Table.atom_step rel.models rel.wf (f.memory.view.loadWord w.toNat)
            have rel' := rel.retable st.ext
            refine ⟨_, _, step, ?_, st.ext, rfl, rfl⟩
            refine rel'.moved (.word S.table.atom.2 :: rest) (S.pc + 1) ?_ touched rfl rfl rfl
              rfl (by rw [← rel.pc]) ?_
            · intro e mem
              rcases List.mem_cons.mp mem with rfl | mem
              · exact st.lt
              · have := restBelow e mem
                have := st.grows
                cases e <;> simp only [Entry.Below] at * <;> first | trivial | omega
            · simp only [List.map_cons, Entry.val, List.cons_append, value, st.value]
              congr 1
              rw [List.map_nil, List.nil_append]
              apply congrArg (· ++ hidden.stack)
              apply List.map_congr_left
              intro e mem
              cases e with
              | word n => simp only [Entry.val, st.agree n (restBelow _ mem)]
              | _ => rfl
        · cases h
    · cases h
  · cases h

/-- The walk's state with the memory changed only within the guarded cells
and none below the floor, the table, variables, heap and floor as they
were. -/
theorem Rel.remember {E : Setting} {S : Sym} {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) (S' : Sym) (table : S'.table = S.table)
    (vars' : S'.vars = S.vars) (heap : S'.heap = S.heap) (floor : S'.floor = S.floor)
    {f' : Asm.Frame}
    (outside : ∀ a, (a < E.cert.frame ∨ E.cert.heapBase ≤ a) →
      f'.memory.view a = f.memory.view a)
    (low : ∀ o, E.prog.cell o = true → o < S.floor →
      f'.memory.view.loadWord o = f.memory.view.loadWord o)
    (returned : f'.returndata = f.returndata) (world : f'.world = f.world)
    (msg : f'.msg = f.msg) (block : f'.block = f.block) (pc : f'.pc = S'.pc)
    (stack : f'.stack = S'.stack.map (Entry.val ν back) ++ hidden.stack)
    (below : ∀ e ∈ S'.stack, e.Below S.table.size) (counterBelow : S'.counter < S.table.size)
    (counter : f'.memory.view.loadWord E.cert.frame = ν S'.counter)
    (cells : ∀ o n, (o, n) ∈ S'.cells →
      E.prog.cell o = true ∧ n < S.table.size ∧ f'.memory.view.loadWord o = ν n) :
    E.Rel S' ν back hidden f' m vars where
  models := table ▸ rel.models
  wf := table ▸ rel.wf
  base :=
    { msg := msg.trans rel.base.msg, block := block.trans rel.base.block
      memory := fun a out => (outside a out).trans (rel.base.memory a out)
      heap := rel.base.heap
      returned := returned.trans rel.base.returned
      short := rel.base.short
      world := by rw [world]; exact rel.base.world }
  pc := pc
  stack := stack
  floor := floor ▸ rel.floor
  under := rel.under.reframe fun o cell lt => low o cell (Nat.lt_of_lt_of_le lt rel.floor)
  below := table ▸ below
  vars := vars' ▸ table ▸ rel.vars
  counterBelow := table ▸ counterBelow
  counter := counter
  heapBelow := heap ▸ table ▸ rel.heapBelow
  heap := heap ▸ rel.heap
  cells := table ▸ cells

theorem write_outside (M : Ir.Memory) {o i : Nat} {d : ByteArray} (out : i < o ∨ o + d.size ≤ i) :
    M.write o d i = M i := by
  simp only [Ir.Memory.write]
  rw [ite_eq_right (by omega)]

theorem loadWord_write_self (M : Ir.Memory) (o : Nat) (w : U256) :
    (M.write o w.toBytes).loadWord o = w := by
  have := Ir.Memory.read_write_self M o w.toBytes
  rw [U256.size_toBytes] at this
  simp only [Ir.Memory.loadWord, this, U256.ofBytes_toBytes]

theorem loadWord_write_apart (M : Ir.Memory) {o o' : Nat} (w : U256)
    (apart : o' + 32 ≤ o ∨ o + 32 ≤ o') : (M.write o w.toBytes).loadWord o' = M.loadWord o' := by
  simp only [Ir.Memory.loadWord]
  rw [Ir.Memory.read_write_apart M (by rw [U256.size_toBytes]; exact apart)]

/-- An `MSTORE` to the counter or to a cell. -/
theorem storeCell_sound {E : Setting} (ok : E.Ok) {S S' : Sym} (h : storeCell E.prog S = some S')
    {ν : Nat → U256} {back : Label} {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine}
    {vars : Ir.Vars} (rel : E.Rel S ν back hidden f m vars)
    (atom : E.program.atoms[f.pc]? = some (.op .mstore)) :
    ∃ f', Asm.step .unbounded E.program f = .next f' ∧
      E.Rel { S' with pc := S'.pc + 1 } ν back hidden f' m vars ∧ S'.table = S.table ∧
      S'.vars = S.vars ∧ S'.heap = S.heap := by
  unfold storeCell at h
  split at h
  · rename_i a v rest shape
    have av : f.stack =
        .word (ν a) :: .word (ν v) :: (rest.map (Entry.val ν back) ++ hidden.stack) := by
      rw [rel.stack, shape]; rfl
    have vBelow : v < S.table.size := by
      have := rel.below (.word v) (by rw [shape]; simp)
      exact this
    have restBelow : ∀ e ∈ rest, e.Below S.table.size := fun e mem =>
      rel.below e (by rw [shape]; simp [mem])
    split at h
    · rename_i w lit
      have value : ν a = w := Table.literal_value rel.models lit
      have step := step_operate (o := .mstore) (vs := [.word (ν a), .word (ν v)])
        (rest := rest.map (Entry.val ν back) ++ hidden.stack) atom rfl (by rw [av]; rfl) rfl
        (mstore_plan f.msg f.block f.toScene (ν a) (ν v))
      rw [value] at step
      refine ⟨_, step, ?_⟩
      have view := Memory.view_write f.memory w.toNat (ν v).toBytes
      have room := ok.room
      split at h
      · rename_i frame
        rw [prog_cert] at frame
        cases h
        refine ⟨rel.remember { S with stack := rest, counter := v, pc := S.pc + 1 } rfl rfl rfl
          rfl ?_ ?_ rfl rfl rfl rfl (by rw [← rel.pc]) (by simp) restBelow vBelow ?_ ?_, rfl,
          rfl, rfl⟩
        · intro i out
          simp only [view]
          exact write_outside _ (by rw [U256.size_toBytes]; omega)
        · intro o cell _
          have := cell_bounds cell
          simp only [prog_cert] at this
          simp only [view]
          rw [loadWord_write_apart _ _ (by omega)]
        · rw [view, frame]
          exact loadWord_write_self _ _ _
        · intro o n mem
          obtain ⟨cell, lt, held⟩ := rel.cells o n mem
          refine ⟨cell, lt, ?_⟩
          have := cell_bounds cell
          simp only [prog_cert] at this
          simp only [view]
          rw [loadWord_write_apart _ _ (by omega)]
          exact held
      · split at h
        · rename_i cell
          simp only [Bool.and_eq_true, decide_eq_true_eq] at cell
          obtain ⟨cell, high⟩ := cell
          cases h
          have bounds := cell_bounds cell
          simp only [prog_cert] at bounds
          refine ⟨rel.remember
              { S with
                stack := rest
                pc := S.pc + 1
                cells := (w.toNat, v) :: S.cells.filter fun c => c.1 != w.toNat }
              rfl rfl rfl rfl ?_ ?_ rfl rfl rfl rfl (by rw [← rel.pc]) (by simp) restBelow
              rel.counterBelow ?_ ?_, rfl, rfl, rfl⟩
          · intro i out
            simp only [view]
            exact write_outside _ (by rw [U256.size_toBytes]; omega)
          · -- The cell written is at the floor or above it.
            intro o cell' lt
            simp only [view]
            rw [loadWord_write_apart _ _ (cells_apart cell' cell (by omega))]
          · simp only [view]
            rw [loadWord_write_apart _ _ (by omega)]
            exact rel.counter
          · intro o n mem
            rcases List.mem_cons.mp mem with same | mem
            · cases same
              exact ⟨cell, vBelow, by simp only [view, loadWord_write_self]⟩
            · have ⟨mem, ne⟩ := List.mem_filter.mp mem
              simp only [bne_iff_ne, ne_eq] at ne
              obtain ⟨cell', lt, held⟩ := rel.cells o n mem
              refine ⟨cell', lt, ?_⟩
              simp only [view]
              rw [loadWord_write_apart _ _ (cells_apart cell' cell ne)]
              exact held
        · cases h
    · cases h
  · cases h

/-- The walk's state with a word pushed over the code's words it keeps,
from a table that extends its own, the memory read as it was. -/
theorem Rel.pushWord {E : Setting} {S : Sym} {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) {t : Table} {ν' : Nat → U256}
    (ext : Table.Ext E.facts S.table ν t ν') {n : Nat} (lt : n < t.size) (rest : List Entry)
    (restBelow : ∀ e ∈ rest, e.Below S.table.size) {f' : Asm.Frame}
    (view : f'.memory.view = f.memory.view) (returned : f'.returndata = f.returndata)
    (world : f'.world = f.world) (msg : f'.msg = f.msg) (block : f'.block = f.block)
    (pc : f'.pc = S.pc + 1)
    (stack : f'.stack = .word (ν' n) :: (rest.map (Entry.val ν back) ++ hidden.stack)) :
    E.Rel { S with table := t, stack := .word n :: rest, pc := S.pc + 1 } ν' back hidden f' m
      vars := by
  have rel' := rel.retable ext
  refine rel'.moved (.word n :: rest) (S.pc + 1) ?_ view returned world msg block pc ?_
  · intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact lt
    · have := restBelow e mem
      have := ext.grows
      cases e <;> simp only [Entry.Below] at * <;> first | trivial | omega
  · rw [stack]
    simp only [List.map_cons, Entry.val, List.cons_append, List.cons.injEq, true_and]
    apply congrArg (· ++ hidden.stack)
    apply List.map_congr_left
    intro e mem
    cases e with
    | word k => simp only [Entry.val, ext.value (restBelow _ mem)]
    | _ => rfl

end Setting

theorem push_plan (k : Fin 33) (v : U256) (msg : Message) (block : Block) (s : Scene) :
    (Op.push k v).plan msg block s [] = .reach [] fun _ => .next [v] s := rfl

namespace Setting

/-- An atom the walk runs as it goes: the assembly steps to a frame the
walk's next state describes, its table extended. -/
theorem internal_sound {E : Setting} (ok : E.Ok) {S S' : Sym}
    (h : internal E.prog S = .next S') {ν : Nat → U256} {back : Label} {hidden : Hidden}
    {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars} (rel : E.Rel S ν back hidden f m vars) :
    ∃ ν' f', Asm.step .unbounded E.program f = .next f' ∧
      E.Rel S' ν' back hidden f' m vars ∧ Table.Ext E.facts S.table ν S'.table ν' ∧
      S'.vars = S.vars ∧ S'.heap = S.heap := by
  have below : ∀ e ∈ S.stack, e.Below S.table.size := rel.below
  unfold internal at h
  split at h
  · cases h
  · cases h
  · rename_i l get
    cases h
    have atom := program_atom rel.pc get
    refine ⟨ν, _, by simp only [Asm.step, atom, advance_unbounded]; rfl, ?_,
      Table.Ext.refl rel.models rel.wf, rfl, rfl⟩
    refine rel.moved (.label l :: S.stack) (S.pc + 1) ?_ rfl rfl rfl rfl rfl
      (by simp only [rel.pc]) (by simp only [rel.stack, List.map_cons, Entry.val,
        List.cons_append])
    intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · trivial
    · exact below e mem
  · rename_i e get
    cases h
    have atom := program_atom rel.pc get
    obtain ⟨ν', st⟩ := Table.add_step (n := .codeEnd e) rel.models rel.wf (by simp [Node.args])
      rfl
    refine ⟨ν', _, by simp only [Asm.step, atom, advance_unbounded]; rfl, ?_, st.ext, rfl, rfl⟩
    refine rel.pushWord st.ext st.lt S.stack below rfl rfl rfl rfl rfl
      (by simp only [rel.pc]) ?_
    simp only [st.value, rel.stack]
    rfl
  · rename_i o get
    have atom := program_atom rel.pc get
    split at h
    · rename_i v handled
      cases h
      obtain ⟨k, rfl⟩ := handling_push handled
      obtain ⟨ν', st⟩ := Table.lit_step rel.models rel.wf (F := E.facts) v
      have step := step_operate (o := .push k v) (vs := []) (rest := f.stack) atom rfl rfl rfl
        (push_plan k v f.msg f.block f.toScene)
      refine ⟨ν', _, step, ?_, st.ext, rfl, rfl⟩
      refine rel.pushWord st.ext st.lt S.stack below rfl rfl rfl rfl rfl
        (by simp only [rel.pc]) ?_
      simp only [st.value, rel.stack]
      rfl
    · rename_i handled
      split at h
      · rename_i stack mv
        cases h
        have kind := handling_move handled
        have mv' := move_map (Entry.val ν back) kind hidden.stack mv
        rw [← rel.stack] at mv'
        have k : o.kind = .move := by
          rcases kind with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        refine ⟨ν, _, step_move atom k mv', ?_, Table.Ext.refl rel.models rel.wf, rfl, rfl⟩
        refine rel.moved stack (S.pc + 1) ?_ rfl rfl rfl rfl rfl (by simp only [rel.pc]) rfl
        intro e mem
        exact below e (move_mem kind mv e mem)
      · cases h
    · rename_i handled
      cases handling_load handled
      split at h
      · rename_i S'' found
        cases h
        obtain ⟨ν', f', step, rel', ext, vars', heap'⟩ :=
          loadCell_sound found rel (by rw [rel.pc, ← prog_atoms]; exact get)
        exact ⟨ν', f', step, rel', ext, vars', heap'⟩
      · cases h
    · rename_i handled
      cases handling_store handled
      split at h
      · rename_i S'' found
        cases h
        obtain ⟨f', step, rel', table, vars', heap'⟩ :=
          storeCell_sound ok found rel (by rw [rel.pc, ← prog_atoms]; exact get)
        refine ⟨ν, f', step, rel', ?_, vars', heap'⟩
        rw [table]
        exact Table.Ext.refl rel.models rel.wf
      · cases h
    · rename_i handled
      obtain ⟨pure, kind⟩ := handling_pure handled
      split at h
      · rename_i args rest ops
        split at h
        · rename_i ns ws
          cases h
          obtain ⟨parts, len⟩ := operands_parts ops
          obtain ⟨nlen, nmem⟩ := words_mem ws
          have inside : ∀ a ∈ ns, a < S.table.size := fun a mem => by
            have := below (.word a) (by rw [← parts]; exact List.mem_append_left _ (nmem a mem))
            exact this
          have restBelow : ∀ e ∈ rest, e.Below S.table.size := fun e mem =>
            below e (by rw [← parts]; exact List.mem_append_right _ mem)
          obtain ⟨v, computes, plan⟩ := plan_pure pure f.msg f.block
            (ws := ns.map ν) (by simp [nlen, len])
          have computes' : compute E.facts.msg E.facts.block o (ns.map ν) = some v := by
            rw [← computes, rel.base.msg, rel.base.block]; rfl
          obtain ⟨ν', st⟩ := Table.op_step rel.models rel.wf inside computes'
          have args' := operands_map (Entry.val ν back) hidden.stack ops
          rw [← rel.stack] at args'
          have step := step_operate atom kind args' (words_val ν back ws) (plan f.toScene)
          refine ⟨ν', _, step, ?_, st.ext, rfl, rfl⟩
          refine rel.pushWord st.ext st.lt rest restBelow rfl rfl rfl rfl rfl
            (by simp only [rel.pc]) ?_
          simp only [st.value]
          rfl
        · cases h
      · cases h
    · cases h

/-- The atoms `advance` runs: the assembly runs on to a frame the state it
stops at describes. -/
theorem advance_sound {E : Setting} (ok : E.Ok) (labels : Bool) :
    ∀ (fuel : Nat) {S S' : Sym}, advance E.prog labels fuel S = .ok S' →
    ∀ {ν : Nat → U256} {back : Label} {hidden : Hidden} {f : Asm.Frame}
      {m : Ir.Machine} {vars : Ir.Vars}, E.Rel S ν back hidden f m vars →
    ∃ ν' f', E.Reaches f f' ∧ E.Rel S' ν' back hidden f' m vars ∧
      Table.Ext E.facts S.table ν S'.table ν' ∧ S'.vars = S.vars ∧ S'.heap = S.heap
  | 0, S, S', h, _, _, _, _, _, _, _ => by simp [advance] at h
  | fuel + 1, S, S', h, ν, back, hidden, f, m, vars, rel => by
    simp only [advance] at h
    split at h
    · rename_i S1 int
      obtain ⟨ν1, f1, step, rel1, ext1, v1, h1⟩ := internal_sound ok int rel
      obtain ⟨ν2, f2, r2, rel2, ext2, v2, h2⟩ := advance_sound ok labels fuel h rel1
      exact ⟨ν2, f2, (Reaches.step step).trans r2, rel2, ext1.trans ext2, v2.trans v1,
        h2.trans h1⟩
    · cases h
    · split at h
      · rename_i l get
        split at h
        · cases h
          exact ⟨ν, f, Reaches.refl _ _, rel, Table.Ext.refl rel.models rel.wf, rfl, rfl⟩
        · have step := step_label (program_atom rel.pc get)
          have rel1 := rel.moved (f' := { f with pc := f.pc + 1 }) S.stack (S.pc + 1) rel.below
            rfl rfl rfl rfl rfl (by simp only [rel.pc]) rel.stack
          obtain ⟨ν2, f2, r2, rel2, ext2, v2, h2⟩ := advance_sound ok labels fuel h rel1
          exact ⟨ν2, f2, (Reaches.step step).trans r2, rel2, ext2, v2, h2⟩
      · cases h
        exact ⟨ν, f, Reaches.refl _ _, rel, Table.Ext.refl rel.models rel.wf, rfl, rfl⟩

/-- A jump `follow` takes. -/
theorem follow_sound {E : Setting} (ok : E.Ok) {S S' : Sym} (h : follow E.prog S = some S')
    {ν : Nat → U256} {back : Label} {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine}
    {vars : Ir.Vars} (rel : E.Rel S ν back hidden f m vars) :
    ∃ f', Asm.step .unbounded E.program f = .next f' ∧ E.Rel S' ν back hidden f' m vars ∧
      S'.table = S.table ∧ S'.vars = S.vars ∧ S'.heap = S.heap := by
  unfold follow at h
  split at h
  · rename_i l rest get shape
    cases found : E.prog.target l with
    | none => rw [found] at h; cases h
    | some t =>
      rw [found] at h
      cases h
      have atom := program_atom rel.pc get
      have stack : f.stack = .label l :: (rest.map (Entry.val ν back) ++ hidden.stack) := by
        rw [rel.stack, shape]; rfl
      refine ⟨{ f with pc := t, stack := rest.map (Entry.val ν back) ++ hidden.stack }, ?_, ?_,
        rfl, rfl, rfl⟩
      · simp only [Asm.step, atom, stack, Asm.Frame.jump, target_eq ok found]
        rfl
      · refine rel.moved rest t (fun e mem => rel.below e (by rw [shape]; simp [mem])) rfl rfl
          rfl rfl rfl rfl rfl
  · cases h

/-- The atoms and jumps `settle` runs. -/
theorem settle_sound {E : Setting} (ok : E.Ok) :
    ∀ (fuel : Nat) {S S' : Sym}, settle E.prog fuel S = .ok S' →
    ∀ {ν : Nat → U256} {back : Label} {hidden : Hidden} {f : Asm.Frame}
      {m : Ir.Machine} {vars : Ir.Vars}, E.Rel S ν back hidden f m vars →
    ∃ ν' f', E.Reaches f f' ∧ E.Rel S' ν' back hidden f' m vars ∧
      Table.Ext E.facts S.table ν S'.table ν' ∧ S'.vars = S.vars ∧ S'.heap = S.heap
  | 0, S, S', h, _, _, _, _, _, _, _ => by simp [settle] at h
  | fuel + 1, S, S', h, ν, back, hidden, f, m, vars, rel => by
    simp only [settle] at h
    cases adv : advance E.prog false E.prog.fuel S with
    | error e => rw [adv] at h; cases h
    | ok S1 =>
      rw [adv] at h
      obtain ⟨ν1, f1, r1, rel1, ext1, v1, h1⟩ := advance_sound ok false _ adv rel
      simp only [ok_bind] at h
      split at h
      · rename_i S2 fol
        obtain ⟨f2, step, rel2, t2, v2, h2⟩ := follow_sound ok fol rel1
        obtain ⟨ν3, f3, r3, rel3, ext3, v3, h3⟩ := settle_sound ok fuel h rel2
        refine ⟨ν3, f3, r1.trans ((Reaches.step step).trans r3), rel3, ?_, v3.trans (v2.trans v1),
          h3.trans (h2.trans h1)⟩
        rw [t2] at ext3
        exact ext1.trans ext3
      · cases h
        exact ⟨ν1, f1, r1, rel1, ext1, v1, h1⟩

end Setting

end Omegyu.Compile.Emit.Check
