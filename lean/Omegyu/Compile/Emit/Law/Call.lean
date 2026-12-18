import Omegyu.Compile.Emit.Law.Account
import Omegyu.Compile.Emit.Law.Resume
import Omegyu.Compile.Emit.Law.Short

/-!
# Effects: calls

`walk_call` proves `WalkOk` for all three call conventions.  Its input and its
output touch no cell, so they are the same bytes in the frame and in the
machine of intermediate code.  A transfer the caller cannot pay fails in
both with nothing returned; otherwise the callee runs, `CallsAgree` gives
its answer, and the frame and the machine resume from it alike, with data
of fewer than `2 ^ 256` bytes (`answer_short`).  Sending value from a static
context faults, an end `Ends` allows.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| a call's value is checked before its target | `walk_call_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

theorem walk_call_inv {p : Prog} {ctx : Ctx} {ok : Ir.Var} {spec : Ir.CallSpec}
    {target value offset size out outSize : Ir.Expr} {rest : Ir.Code} {S : Sym}
    {recs : List Record}
    (h : walk p ctx (.call ok spec target value offset size out outSize rest) S = .ok recs) :
    ∃ S1 ns S2, nums p.cert.runtimeSize S
        (if spec.kind.noTransfer then [target, offset, size, out, outSize]
          else [target, value, offset, size, out, outSize]) = .ok (S1, ns) ∧
      callEffect p S1 (callOp spec.kind) spec.gas ns = .ok S2 ∧
      walk p ctx rest (({ S2 with
        table := S2.table.atom.1, stack := .word S2.table.size :: S2.stack } : Sym).bind ok
          S2.table.size) = .ok recs := by
  rw [walk] at h
  obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
  obtain ⟨S2, he, h⟩ := bind_eq_ok h
  exact ⟨S1, ns, S2, hns, he, h⟩

namespace Setting

/-- The code after a call runs on from the frame the call resumes in: its
word pushed, the bytes it returned written to the output, the world and the
data returned as the call left them. -/
theorem call_tail {E : Setting} (ok : E.Ok) {ctx : Ctx} {okv : Ir.Var} {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S S3 : Sym} {rest3 : List Entry} {recs : List Record}
    (hw : walk E.prog ctx rest (({ S3 with
      table := S3.table.atom.1, stack := .word S3.table.size :: rest3, pc := S3.pc + 1 } : Sym).bind
        okv S3.table.size) = .ok recs)
    {ν ν3 : Nat → U256} {back : Label} {hidden : Hidden} {f3 : Asm.Frame} {m : Ir.Machine}
    {s : Ir.Scope} {T : Obligations} (rel3 : E.Rel S3 ν3 back hidden f3 m s.vars)
    (restBelow : ∀ e ∈ rest3, e.Below S3.table.size) (agree : Agree ν ν3 S.table.size)
    (le : S.table.size ≤ S3.table.size) (sc : E.Scoped ctx s T ν S.table.size back hidden)
    (recOk : ∀ r ∈ recs, E.RecOk back hidden T ν S.table.size r)
    {out outSize : U256} {data : ByteArray} {w : World} {after : Ir.Machine} {scene : Scene}
    (sview : scene.memory.view = f3.memory.view)
    (miss : Ir.Cells.hit E.c.cells out.toNat
      (data.extract 0 (min outSize.toNat data.size)).size = false)
    (mir : Mirrors E.msg.self after w) (short : data.size < 2 ^ 256) {x : U256}
    {succeeded : Bool} (hx : x = Ir.ofBool succeeded)
    (live : rest.run E.c { s with vars := s.vars.set okv (Ir.ofBool succeeded) }
      { after with
        returned := data
        memory := m.memory.write out.toNat (data.extract 0 (min outSize.toNat data.size))
        heap := m.heap } ≠ .touched) :
    E.Good
      { f3 with
        toScene :=
          scene.resumed (Memory.range out outSize).1 (Memory.range out outSize).2 data w
        pc := f3.pc + 1, stack := .word x :: (rest3.map (Entry.val ν3 back) ++ hidden.stack) }
      (rest.run E.c { s with vars := s.vars.set okv (Ir.ofBool succeeded) }
        { after with
          returned := data
          memory := m.memory.write out.toNat (data.extract 0 (min outSize.toNat data.size))
          heap := m.heap }) := by
  subst hx
  have rel' := rel3.resume ok rest3 restBelow miss
    (f' := { f3 with
      toScene :=
        scene.resumed (Memory.range out outSize).1 (Memory.range out outSize).2 data w
      pc := f3.pc + 1
      stack := .word (Ir.ofBool succeeded) :: (rest3.map (Entry.val ν3 back) ++ hidden.stack) })
    (m' := { after with
      returned := data
      memory := m.memory.write out.toNat (data.extract 0 (min outSize.toNat data.size))
      heap := m.heap })
    (by simp only [resumed_view, sview]) rfl rfl rfl (by simp [rel3.pc]) rfl rfl rfl short
    (mirrors_recall mir _ _ _)
  rcases read_tail ih hw (Reaches.refl _ _) rel' agree le sc recOk with t | g
  · exact absurd t live
  · exact g

/-- After the callee answered, the frame resumes as the context's answer
says: the word, the bytes returned and the world. -/
theorem answered_good {E : Setting} (ok : E.Ok) {ctx : Ctx} {okv : Ir.Var} {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S S3 : Sym} {rest3 : List Entry} {recs : List Record}
    (hw : walk E.prog ctx rest (({ S3 with
      table := S3.table.atom.1, stack := .word S3.table.size :: rest3, pc := S3.pc + 1 } : Sym).bind
        okv S3.table.size) = .ok recs)
    {ν ν3 : Nat → U256} {back : Label} {hidden : Hidden} {f3 : Asm.Frame} {m : Ir.Machine}
    {s : Ir.Scope} {T : Obligations} (rel3 : E.Rel S3 ν3 back hidden f3 m s.vars)
    (restBelow : ∀ e ∈ rest3, e.Below S3.table.size) (agree : Agree ν ν3 S.table.size)
    (le : S.table.size ≤ S3.table.size) (sc : E.Scoped ctx s T ν S.table.size back hidden)
    (recOk : ∀ r ∈ recs, E.RecOk back hidden T ν S.table.size r)
    {out outSize : U256} {scene : Scene} (sview : scene.memory.view = f3.memory.view)
    (sworld : scene.world = f3.world) {said : Ir.Answer} {succeeded : Bool}
    {output : ByteArray} {after : Ir.Machine}
    (hc : (match said with
      | .returned output after => (true, output, after)
      | .reverted output => (false, output, m)) = (succeeded, output, after))
    {outcome : Outcome} {w : World} (ans : Answers E.msg.self said outcome w)
    (short : outcome.Short) (miss : Ir.Cells.hit E.c.cells out.toNat
      (output.extract 0 (min outSize.toNat output.size)).size = false)
    (live : rest.run E.c { s with vars := s.vars.set okv (Ir.ofBool succeeded) }
      { after with
        returned := output
        memory := m.memory.write out.toNat (output.extract 0 (min outSize.toNat output.size))
        heap := m.heap } ≠ .touched) :
    E.Good
      { f3 with
        toScene :=
          (scene.afterCall (Memory.range out outSize).1 (Memory.range out outSize).2 outcome w).2
        pc := f3.pc + 1
        stack :=
          .word (scene.afterCall (Memory.range out outSize).1 (Memory.range out outSize).2
            outcome w).1 :: (rest3.map (Entry.val ν3 back) ++ hidden.stack) }
      (rest.run E.c { s with vars := s.vars.set okv (Ir.ofBool succeeded) }
        { after with
          returned := output
          memory := m.memory.write out.toNat (output.extract 0 (min outSize.toNat output.size))
          heap := m.heap }) := by
  have mine : Mirrors E.msg.self m scene.world := by rw [sworld]; exact rel3.base.world
  cases said with
  | returned o' a' =>
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    cases outcome with
    | returned d =>
      obtain ⟨rfl, mir⟩ := ans
      exact call_tail ok ih hw rel3 restBelow agree le sc recOk sview miss mir short rfl live
    | reverted d => exact ans.elim
    | failed _ => exact ans.elim
  | reverted o' =>
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    cases outcome with
    | returned d => exact ans.elim
    | reverted d =>
      obtain rfl := ans
      exact call_tail ok ih hw rel3 restBelow agree le sc recOk sview miss mine short rfl live
    | failed _ =>
      obtain rfl := ans
      exact call_tail ok ih hw rel3 restBelow agree le sc recOk sview miss mine
        (Nat.two_pow_pos 256) rfl live

/-- A call, whose answers are as the context says. -/
theorem walk_call {E : Setting} (ok : E.Ok) (calls : CallsAgree E.c E.block E.msg E.depth)
    {ctx : Ctx} {okv : Ir.Var} {spec : Ir.CallSpec} {target value offset size out outSize : Ir.Expr}
    {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.call okv spec target value offset size out outSize rest) S =
      .ok recs) :
    E.WalkOk ctx (.call okv spec target value offset size out outSize rest) S recs := by
  obtain ⟨kind, gas⟩ := spec
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ns, S2, hns, he, hw⟩ := walk_call_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := nums_sound ok _ hns rel.models rel.wf rel.vars
  obtain ⟨S3, g, rest3, ν3, f3, r3, rel3, ext3, _, _, atom3, stack3, rfl, args3, operand⟩ :=
    callEffect_sound ok he (rel.retable ext1)
  dsimp only at val1 atom3 args3
  have vals := (List.map_congr_left fun n mem => ext3.value (lt1 n mem)).trans val1
  have agree : Agree ν ν3 S.table.size := ext1.agree.trans ext3.agree ext1.grows
  have le : S.table.size ≤ S3.table.size := Nat.le_trans ext1.grows ext3.grows
  have restBelow : ∀ e ∈ rest3, e.Below S3.table.size := fun e mem =>
    rel3.below e (by rw [stack3]; exact List.mem_cons_of_mem _ (List.mem_append_right _ mem))
  have msg := rel3.base.msg
  have self : E.c.address = E.msg.self := ok.facts.address
  by_cases touched :
      (Ir.Code.call okv ⟨kind, gas⟩ target value offset size out outSize rest).run E.c s m = .touched
  · exact .inl touched
  right
  apply r3
  have missIn : Ir.Cells.hit E.c.cells (offset.eval E.c s.vars).toNat
      (size.eval E.c s.vars).toNat = false := by
    cases hh : Ir.Cells.hit E.c.cells (offset.eval E.c s.vars).toNat (size.eval E.c s.vars).toNat
    · rfl
    · exact absurd (by simp only [Ir.Code.run, hh, ↓reduceIte]) touched
  generalize hcall : m.called E.c ⟨kind, gas⟩ ((target.eval E.c s.vars).setWidth 160)
    (value.eval E.c s.vars)
    (m.memory.read (offset.eval E.c s.vars).toNat (size.eval E.c s.vars).toNat) = res
  obtain ⟨succeeded, output, after⟩ := res
  have run : (Ir.Code.call okv ⟨kind, gas⟩ target value offset size out outSize rest).run E.c s m =
      if Ir.Cells.hit E.c.cells (out.eval E.c s.vars).toNat
        (output.extract 0 (min (outSize.eval E.c s.vars).toNat output.size)).size then .touched
      else
        rest.run E.c { s with vars := s.vars.set okv (Ir.ofBool succeeded) }
          { after with
            returned := output
            memory := m.memory.write (out.eval E.c s.vars).toNat
              (output.extract 0 (min (outSize.eval E.c s.vars).toNat output.size))
            heap := m.heap } := by
    simp only [Ir.Code.run, missIn, Bool.false_eq_true, ↓reduceIte, hcall]
  rw [run] at touched ⊢
  have missOut : Ir.Cells.hit E.c.cells (out.eval E.c s.vars).toNat
      (output.extract 0 (min (outSize.eval E.c s.vars).toNat output.size)).size = false := by
    cases hh : Ir.Cells.hit E.c.cells (out.eval E.c s.vars).toNat
      (output.extract 0 (min (outSize.eval E.c s.vars).toNat output.size)).size
    · rfl
    · exact absurd (by simp only [hh, ↓reduceIte]) touched
  simp only [missOut, Bool.false_eq_true, ↓reduceIte] at touched ⊢
  have data : (f3.memory.touch (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).1
      (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).2).read
      (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).1
      (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).2 =
      m.memory.read (offset.eval E.c s.vars).toNat (size.eval E.c s.vars).toNat := by
    rw [read_range_view, Memory.view_touch]
    exact Base.read_miss ok rel3.base missIn
  by_cases noPay : kind.noTransfer = true
  · simp only [noPay, ↓reduceIte] at vals
    rcases ns with _ | ⟨t, _ | ⟨o, _ | ⟨z, _ | ⟨u, _ | ⟨us, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false] at vals
    obtain ⟨ht, ho, hz, hu, hus, -⟩ := vals
    simp only [List.map_cons, List.map_nil, ht, ho, hz, hu, hus] at args3
    have plan := noTransfer_plan f3.msg f3.block f3.toScene kind noPay (ν3 g)
      (target.eval E.c s.vars) (value.eval E.c s.vars)
      (offset.eval E.c s.vars) (size.eval E.c s.vars) (out.eval E.c s.vars)
      (outSize.eval E.c s.vars)
    have operation : (callOp kind).kind = .operation := by cases kind <;> rfl
    have step := step_operate_invoke atom3 operation args3 (words_word [ν3 g, target.eval E.c s.vars,
      offset.eval E.c s.vars, size.eval E.c s.vars, out.eval E.c s.vars,
      outSize.eval E.c s.vars]) plan
    refine Good.call step fun fuel outcome w hans => ?_
    have budget (xs : List U256) :
        (callOp kind).budget (ν3 g :: xs) = Ir.CallSpec.budget ⟨kind, gas⟩ (value.eval E.c s.vars) := by
      rw [operand]
      cases kind <;> first | rfl | contradiction
    rw [rel3.base.block, budget] at hans
    simp only [Ir.Machine.called, noPay, ↓reduceIte] at hcall
    have ans := answers_of calls (gas := gas) (kind := kind) (value := value.eval E.c s.vars)
      (to := Address.ofWord (target.eval E.c s.vars))
      (input := m.memory.read (offset.eval E.c s.vars).toNat (size.eval E.c s.vars).toNat)
      rel3.base.world (paid := m) (by rw [ite_eq_left noPay]) (by rw [ite_eq_left noPay])
      (by rw [data, msg]) hans
    rw [ite_eq_left noPay] at ans
    have hc : (match E.c.call ⟨kind, gas⟩ (Address.ofWord (target.eval E.c s.vars))
        0
        (m.memory.read (offset.eval E.c s.vars).toNat (size.eval E.c s.vars).toNat) m with
      | .returned output after => (true, output, after)
      | .reverted output => (false, output, m)) = (succeeded, output, after) := hcall
    have good := answered_good ok ih hw rel3 restBelow agree le sc recOk
      (scene := { f3.toScene with
        memory := f3.memory.touch
          (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).1
          (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).2 })
      (Memory.view_touch _ _ _) rfl hc ans (answer_short hans) missOut touched
    exact good
  · have ordinary : kind = .ordinary := by cases kind <;> first | rfl | contradiction
    subst kind
    simp only [Ir.CallKind.noTransfer, Bool.false_eq_true, ↓reduceIte] at vals
    rcases ns with _ | ⟨t, _ | ⟨v, _ | ⟨o, _ | ⟨z, _ | ⟨u, _ | ⟨us, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false] at vals
    obtain ⟨ht, hv, ho, hz, hu, hus, -⟩ := vals
    simp only [List.map_cons, List.map_nil, ht, hv, ho, hz, hu, hus] at args3
    have plan := call_plan f3.msg f3.block f3.toScene (ν3 g) (target.eval E.c s.vars)
      (value.eval E.c s.vars) (offset.eval E.c s.vars) (size.eval E.c s.vars)
      (out.eval E.c s.vars) (outSize.eval E.c s.vars)
    have words := words_word [ν3 g, target.eval E.c s.vars, value.eval E.c s.vars,
      offset.eval E.c s.vars, size.eval E.c s.vars, out.eval E.c s.vars, outSize.eval E.c s.vars]
    by_cases forbidden : f3.msg.static = true ∧ value.eval E.c s.vars ≠ 0
    · simp only [forbidden.1, forbidden.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        at plan
      have step := step_operate_fault atom3 rfl args3 words plan
      have static : E.msg.static = true := by rw [← msg]; exact forbidden.1
      exact Good.halted step (fun _ no => by cases no) (.inr (.inr ⟨static, .inr rfl, rfl⟩))
    simp only [forbidden, ↓reduceIte] at plan
    have hc : m.called E.c ⟨.ordinary, gas⟩ (Address.ofWord (target.eval E.c s.vars))
        (value.eval E.c s.vars)
        (m.memory.read (offset.eval E.c s.vars).toNat (size.eval E.c s.vars).toNat) =
        (succeeded, output, after) := hcall
    have mine : Mirrors E.msg.self m f3.world := rel3.base.world
    cases htr : f3.toScene.world.transfer f3.msg.self (Address.ofWord (target.eval E.c s.vars))
        (value.eval E.c s.vars) with
    | none =>
      rw [htr] at plan
      rw [msg] at htr
      have pay := pay_none mine htr
      simp only [Ir.Machine.called, Ir.CallKind.noTransfer, Bool.false_eq_true, ↓reduceIte, self, pay, Prod.mk.injEq]
        at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      apply Reaches.step (step_operate atom3 rfl args3 words plan)
      have good := call_tail ok ih hw rel3 restBelow agree le sc recOk
        (scene := { f3.toScene with
          memory := f3.memory.touch
            (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).1
            (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).2 })
        (Memory.view_touch _ _ _) missOut mine (Nat.two_pow_pos 256) (x := 0) rfl touched
      exact good
    | some sent =>
      rw [htr] at plan
      rw [msg] at htr
      obtain ⟨paid, pay⟩ := pay_some mine htr
      simp only [Ir.Machine.called, Ir.CallKind.noTransfer, Bool.false_eq_true, ↓reduceIte, self, pay] at hc
      refine Good.call (step_operate_invoke atom3 rfl args3 words plan)
        fun fuel outcome w hans => ?_
      rw [rel3.base.block, operand] at hans
      have ans := answers_of calls (gas := gas) (kind := .ordinary) (world := f3.world)
        (to := Address.ofWord (target.eval E.c s.vars)) (value := value.eval E.c s.vars)
        (sent := sent) mine pay htr (by rw [data, msg]; rfl) hans
      have good := answered_good ok ih hw rel3 restBelow agree le sc recOk
        (scene := { f3.toScene with
          memory := f3.memory.touch
            (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).1
            (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).2 })
        (Memory.view_touch _ _ _) rfl hc ans (answer_short hans) missOut touched
      exact good

end Setting

end Omegyu.Compile.Emit.Check
