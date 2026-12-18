import Omegyu.Compile.Emit.Law.Bytes
import Omegyu.Compile.Emit.Law.End

/-!
# Effects: a call's step and the frame it resumes

What `walk_call` needs about one call: the checker's operands, including
the requested gas (`callEffect_sound`), the machine's step into the
callee (`step_operate_invoke`, `Good.call`), the context's answer to the
message the frame sends (`answers_of`), a payment refused or made alike by
the world and the machine (`pay_none`, `pay_some`), and the walk's relation
for the frame the call resumes in (`Rel.resume`).

With an unchanged control passing, `noTransfer_plan` rejected four
changes to the delegate message. Selecting the target's storage, using
the parent as sender, dropping the inherited value and dropping the
static restriction each broke the plan equality.
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-- A callee that does not answer has exhausted its steps. -/
theorem answer_error {budget : Option Nat} {depth : Nat} {msg : Message} {world : World} {callee : Unit → Result}
    {r : Result} (h : answer budget depth msg world callee = .error r) : r.outcome.exhausted = true := by
  unfold answer at h
  split at h
  · cases h
  · split at h
    · cases h
    · unfold Result.settle at h
      split at h
      · cases h
        assumption
      · cases h

/-- The step of a call: the frame resumes after the callee's answer with
its word pushed and its scene as the answer leaves it. -/
theorem step_operate_invoke {P : Asm.Program} {f : Asm.Frame} {o : Op}
    (atom : P.atoms[f.pc]? = some (.op o)) (kind : o.kind = .operation) {vs rest : List Asm.Val}
    (args : operands? o.takes f.stack = some (vs, rest)) {ws : List U256}
    (words : Asm.Val.words vs = some ws) {rs : List (Nat × Nat)} {msg : Message}
    {world : World} {resume : Outcome → World → U256 × Scene}
    (plan : o.plan f.msg f.block f.toScene ws = .reach rs fun _ => .invoke msg world resume) :
    Asm.step .unbounded P f = .call (o.budget ws) msg world fun outcome world =>
      { f with
        toScene := (resume outcome world).2, pc := f.pc + 1
        stack := .word (resume outcome world).1 :: rest } := by
  simp only [Asm.step, atom, kind, Asm.Frame.operate, args, words, plan, perform_unbounded]

/-- The two six-argument calls differ only in the message they send. -/
theorem noTransfer_plan (msg : Message) (block : Block) (s : Scene) (kind : Ir.CallKind)
    (noPay : kind.noTransfer = true) (g to value i n o k : U256) :
    (callOp kind).plan msg block s [g, to, i, n, o, k] =
      .reach [Memory.range i n, Memory.range o k] fun _ =>
        .call (calleeMessage msg s.world kind (Address.ofWord to) value
            ((s.memory.touch (Memory.range i n).1 (Memory.range i n).2).read
              (Memory.range i n).1 (Memory.range i n).2))
          s.world { s with memory := s.memory.touch (Memory.range i n).1 (Memory.range i n).2 }
          (Memory.range o k).1 (Memory.range o k).2 := by
  cases kind <;> first | rfl | contradiction

theorem call_plan (msg : Message) (block : Block) (s : Scene) (g to v i n o k : U256) :
    Op.call.plan msg block s [g, to, v, i, n, o, k] =
      if msg.static ∧ v ≠ 0 then .fault .staticValue
      else
        .reach [Memory.range i n, Memory.range o k] fun _ =>
          match s.world.transfer msg.self (Address.ofWord to) v with
          | none =>
            .next [0]
              ({ s with memory := s.memory.touch (Memory.range i n).1 (Memory.range i n).2 }.resumed
                (Memory.range o k).1 (Memory.range o k).2 .empty s.world)
          | some world =>
            .call
              { self := Address.ofWord to, code := s.world.executable (Address.ofWord to)
                caller := msg.self, origin := msg.origin, tx := msg.tx, value := v
                data := (s.memory.touch (Memory.range i n).1 (Memory.range i n).2).read
                  (Memory.range i n).1 (Memory.range i n).2
                static := msg.static }
              world { s with memory := s.memory.touch (Memory.range i n).1 (Memory.range i n).2 }
              (Memory.range o k).1 (Memory.range o k).2 := rfl

/-- A write of no bytes leaves memory. -/
theorem write_of_size_zero (M : Ir.Memory) (o : Nat) {d : ByteArray} (h : d.size = 0) :
    M.write o d = M := by
  funext i
  simp only [Ir.Memory.write]
  rw [ite_eq_right]
  intro inside
  omega

/-- The bytes a resumed caller holds: those a call returned, as many as fit
in the output, written at the output. -/
theorem resumed_view (s : Scene) (out outSize : U256) (data : ByteArray) (w : World) :
    (s.resumed (Memory.range out outSize).1 (Memory.range out outSize).2 data w).memory.view =
      s.memory.view.write out.toNat (data.extract 0 (min outSize.toNat data.size)) := by
  simp only [Scene.resumed, Memory.view_write, Memory.view_touch]
  unfold Memory.range
  split
  · rename_i zero
    subst zero
    rw [write_of_size_zero _ _ (by simp), write_of_size_zero _ _ (by simp)]
  · rfl

/-- A machine with what a call leaves in memory, returned and the heap
mirrors what the machine mirrors. -/
theorem mirrors_recall {self : Address} {m : Ir.Machine} {w : World} (mir : Mirrors self m w)
    (returned : ByteArray) (memory : Ir.Memory) (heap : Nat) :
    Mirrors self { m with returned, memory, heap } w :=
  Mirrors.remachine (m := m) mir rfl rfl rfl rfl rfl

/-- A transfer the world refuses is a payment the machine refuses. -/
theorem pay_none {self to : Address} {m : Ir.Machine} {w : World} {v : U256}
    (mir : Mirrors self m w) (h : w.transfer self to v = none) : m.pay self to v = none := by
  have held := Mirrors.balance mir self
  simp only [Ir.Machine.holds, ↓reduceIte] at held
  unfold World.transfer at h
  by_cases short : (w.account self).balance < v
  · rw [held] at short
    simp only [Ir.Machine.pay, short, ↓reduceIte]
  · simp only [short, ↓reduceIte] at h
    cases h

/-- A transfer the world makes is a payment the machine makes. -/
theorem pay_some {self to : Address} {m : Ir.Machine} {w w' : World} {v : U256}
    (mir : Mirrors self m w) (h : w.transfer self to v = some w') :
    ∃ paid, m.pay self to v = some paid := by
  have held := Mirrors.balance mir self
  simp only [Ir.Machine.holds, ↓reduceIte] at held
  unfold World.transfer at h
  by_cases enough : (w.account self).balance < v
  · simp only [enough, ↓reduceIte] at h
    cases h
  · rw [held] at enough
    simp only [Ir.Machine.pay, enough, ↓reduceIte]
    split <;> exact ⟨_, rfl⟩

namespace Setting

/-- The checked operand is the reference GAS word or exactly the
requested literal, including when the emitter reuses a stack word. -/
theorem callEffect_sound {E : Setting} (ok : E.Ok) {S S' : Sym} {o : Op} {xs : List Nat} {gas : CallGas}
    (h : callEffect E.prog S o gas xs = .ok S') {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) :
    ∃ S1 g rest ν1 f1, E.Reaches f f1 ∧ E.Rel S1 ν1 back hidden f1 m vars ∧
      Table.Ext E.facts S.table ν S1.table ν1 ∧ S1.vars = S.vars ∧ S1.heap = S.heap ∧
      E.program.atoms[f1.pc]? = some (.op o) ∧ S1.stack = .word g :: (xs.map .word ++ rest) ∧
      S' = { S1 with stack := rest, pc := S1.pc + 1 } ∧
      operands? o.takes f1.stack =
        some (.word (ν1 g) :: (xs.map ν1).map .word,
          rest.map (Entry.val ν1 back) ++ hidden.stack) ∧
      ν1 g = gas.word := by
  have step : ∃ ν', Table.Step E.facts S.table ν (gasOperand S.table gas).1
      (gasOperand S.table gas).2 gas.word ν' := by
    cases gas with
    | all => exact Table.op_step (o := .gas) (args := []) rel.models rel.wf (by simp) rfl
    | request n _ => exact Table.lit_step rel.models rel.wf (BitVec.ofNat 256 n)
  obtain ⟨v, st⟩ := step
  let g := (gasOperand S.table gas).2
  obtain ⟨t, rest, v', frame, reached, related, ext, vars, heap, atOp, stack, _, next, args⟩ :=
    effect_sound ok (xs := g :: xs) h (rel.retable st.ext)
  refine ⟨t, g, rest, v', frame, reached, related, st.ext.trans ext, vars, heap, atOp,
    ?_, next, ?_, (ext.value st.lt).trans st.value⟩
  · simpa only [List.map_cons, List.cons_append] using stack
  · simpa only [List.map_cons] using args

/-- A frame that calls: good for an outcome when the frame resumed after
every answer of the callee is. -/
theorem Good.call {budget : Option Nat} {E : Setting} {f : Asm.Frame} {o : Ir.Outcome} {msg : Message}
    {world : World} {resume : Outcome → World → Asm.Frame}
    (h : Asm.step .unbounded E.program f = .call budget msg world resume)
    (next : ∀ fuel outcome w,
      answer budget E.depth msg world (fun _ => Evm.Frame.run .unbounded fuel (E.depth + 1) world
        (.enter f.block msg world)) = .ok (outcome, w) → E.Good (resume outcome w) o) :
    E.Good f o := by
  intro fuel
  cases fuel with
  | zero => exact ⟨_, rfl, .inl rfl⟩
  | succ fuel =>
    simp only [Asm.run, h]
    cases ans : answer budget E.depth msg world (fun _ => Evm.Frame.run .unbounded fuel (E.depth + 1)
        world (.enter f.block msg world)) with
    | error r => exact ⟨_, rfl, .inl (answer_error ans :)⟩
    | ok pair =>
      obtain ⟨outcome, w⟩ := pair
      exact next fuel outcome w ans fuel

/-- How a call the frame makes ends, as the context says. -/
theorem answers_of {E : Setting} (agree : CallsAgree E.c E.block E.msg E.depth)
    {m paid : Ir.Machine} {world sent : World}
    {kind : Ir.CallKind} {gas : CallGas} {to : Address} {value : U256} {input : ByteArray} {fuel : Nat}
    {msg : Message} (mir : Mirrors E.msg.self m world)
    (pay : (if kind.noTransfer then some m else m.pay E.msg.self to value) = some paid)
    (send : (if kind.noTransfer then some world else world.transfer E.msg.self to value) = some sent)
    (hmsg : msg = calleeMessage E.msg world kind to value input) {outcome : Outcome}
    {w : World}
    (ans : answer (Ir.CallSpec.budget ⟨kind, gas⟩ value) E.depth msg sent (fun _ => Evm.Frame.run .unbounded fuel (E.depth + 1) sent
      (.enter E.block msg sent)) = .ok (outcome, w)) :
    Answers E.msg.self (E.c.call ⟨kind, gas⟩ to (if kind.noTransfer then 0 else value) input paid) outcome w := by
  subst hmsg
  have agrees := agree.call m paid world sent kind gas to value input fuel mir pay send
  simp only at agrees
  rw [ans] at agrees
  exact agrees

/-- The walk's state after a call: its word pushed, the bytes it returned
written to the output, and the world, the data returned and the machine as
the call left them. -/
theorem Rel.resume {E : Setting} (ok : E.Ok) {S : Sym} {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) (rest : List Entry)
    (restBelow : ∀ e ∈ rest, e.Below S.table.size) {x : U256} {o : Nat} {d : ByteArray}
    (miss : Ir.Cells.hit E.c.cells o d.size = false) {f' : Asm.Frame} {m' : Ir.Machine}
    (view : f'.memory.view = f.memory.view.write o d) (mmemory : m'.memory = m.memory.write o d)
    (msg : f'.msg = f.msg) (block : f'.block = f.block) (pc : f'.pc = S.pc + 1)
    (stack : f'.stack = .word x :: (rest.map (Entry.val ν back) ++ hidden.stack))
    (mheap : m'.heap = m.heap) (returned : f'.returndata = m'.returned)
    (short : m'.returned.size < 2 ^ 256) (world : Mirrors E.msg.self m' f'.world) :
    E.Rel { S with table := S.table.atom.1, stack := .word S.table.size :: rest, pc := S.pc + 1 }
      (upd ν S.table.size x) back hidden f' m' vars := by
  have st := Table.atom_step rel.models rel.wf x
  refine (rel.retable st.ext).recall ok (.word S.table.size :: rest) (S.pc + 1) ?_ miss view
    mmemory msg block pc ?_ mheap returned short world
  · intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact st.lt
    · have := restBelow e mem
      have := st.ext.grows
      cases e <;> simp only [Entry.Below] at * <;> first | trivial | omega
  · rw [stack]
    simp only [List.map_cons, Entry.val, List.cons_append, List.cons.injEq]
    refine ⟨by rw [upd_self], ?_⟩
    apply congrArg (· ++ hidden.stack)
    apply List.map_congr_left
    intro e mem
    cases e with
    | word k => simp only [Entry.val, st.ext.value (restBelow _ mem)]
    | _ => rfl

end Setting

end Omegyu.Compile.Emit.Check
