import Omegyu.Compile.Emit.Law.Account
import Omegyu.Compile.Emit.Law.Resume
import Omegyu.Compile.Emit.Law.Short
import Omegyu.Ir.Law.Free

/-!
# Contract creation

The constructor gets a copy of the input. The parent keeps its memory and
resumes with the address or zero on the stack. The constructor can change
the world even when it fails, since the creator's nonce may have advanced.

Isolated mutations rejected with passing controls

| Mutation | Rejected at |
|---|---|
| Check size before offset, or check CREATE for both opcodes | `walk_create_inv` |
| Refuse exactly 49152 bytes as well as larger inputs | `create_plan` |
| Resume after a revert with the parent's previous return buffer | `create_short` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

theorem walk_create_inv {p : Prog} {ctx : Ctx} {v : Ir.Var} {value offset size : Ir.Expr}
    {salt : Option Ir.Expr} {rest : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.create v value offset size salt rest) S = .ok recs) :
    ∃ S1 ns S2 n, nums p.cert.runtimeSize S (value :: offset :: size :: salt.toList) =
        .ok (S1, ns) ∧
      effectResult p S1 (createOp salt) ns = .ok (S2, n) ∧
      walk p ctx rest (S2.bind v n) = .ok recs := by
  rw [walk] at h
  obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
  obtain ⟨⟨S2, n⟩, he, h⟩ := bind_eq_ok h
  exact ⟨S1, ns, S2, n, hns, he, h⟩

theorem create_plan (msg : Message) (block : Block) (s : Scene) (c : Ir.Context)
    (ρ : Ir.Vars) (value offset size : Ir.Expr) (salt : Option Ir.Expr) :
    let i := offset.eval c ρ
    let n := size.eval c ρ
    (createOp salt).plan msg block s ((value :: offset :: size :: salt.toList).map (·.eval c ρ)) =
      if msg.static then .fault .staticWrite
      else if n.toNat > 49152 then .fault .initCodeSize
      else .reach [Memory.range i n] fun _ =>
        .create msg { s with memory := s.memory.touch (Memory.range i n).1 (Memory.range i n).2 }
          (value.eval c ρ) (s.memory.read (Memory.range i n).1 (Memory.range i n).2)
          (salt.map (·.eval c ρ)) := by
  cases salt <;> rfl

theorem create_invokes (msg : Message) (s : Scene) (value : U256) (init : ByteArray)
    (salt : Option U256) :
    ∃ child w resume, Effect.create msg s value init salt = .invoke child w resume :=
  ⟨_, _, _, rfl⟩

theorem create_short {parent child : Message} {s : Scene} {value : U256} {init : ByteArray}
    {salt : Option U256} {w after : World} {resume : Outcome → World → U256 × Scene}
    {o : Outcome} (effect : Effect.create parent s value init salt = .invoke child w resume)
    (short : o.Short) : (resume o after).2.returndata.size < 2 ^ 256 := by
  simp only [Effect.create] at effect
  generalize Creation.address _ _ _ _ = target at effect
  generalize s.world.beginCreation _ _ _ = start at effect
  cases start <;> cases effect <;> cases o with
  | failed fault => cases fault <;> exact Nat.two_pow_pos 256
  | returned code =>
    simp only [Scene.afterCreate]
    first | exact Nat.two_pow_pos 256 | split <;> exact Nat.two_pow_pos 256
  | reverted => first | exact short | exact Nat.two_pow_pos 256

namespace Setting

theorem walk_create {E : Setting} (ok : E.Ok) (calls : CallsAgree E.c E.block E.msg E.depth)
    {ctx : Ctx} {v : Ir.Var} {value offset size : Ir.Expr} {salt : Option Ir.Expr}
    {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.create v value offset size salt rest) S = .ok recs) :
    E.WalkOk ctx (.create v value offset size salt rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ns, S2, n, hns, he, hw⟩ := walk_create_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := nums_sound ok _ hns rel.models rel.wf rel.vars
  obtain ⟨S2', eff, rfl, rfl⟩ := effectResult_inv he
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, _, _, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound ok eff (rel.retable ext1)
  have vals := (List.map_congr_left fun n mem => ext3.value (lt1 n mem)).trans val1
  rw [vals] at args3
  have operation : (createOp salt).kind = .operation := by cases salt <;> rfl
  have plan := create_plan f3.msg f3.block f3.toScene E.c s.vars value offset size salt
  dsimp only at plan
  by_cases static : f3.msg.static = true
  · simp only [static, ↓reduceIte] at plan
    right
    apply r3
    exact Good.staticWrite (step_operate_fault atom3 operation args3 (words_word _) plan)
      (by rw [← rel3.base.msg]; exact static)
  by_cases big : (size.eval E.c s.vars).toNat > 49152
  · simp only [static, big, ↓reduceIte] at plan
    simp only [Ir.Code.run, big, ↓reduceIte]
    right
    apply r3
    exact Good.halted (step_operate_fault atom3 operation args3 (words_word _) plan)
      (fun _ no => by cases no) (.inr (.inl rfl))
  cases miss : Ir.Cells.hit E.c.cells (offset.eval E.c s.vars).toNat
      (size.eval E.c s.vars).toNat with
  | true => left; simp only [Ir.Code.run, big, miss, ↓reduceIte]
  | false =>
    by_cases touched : (Ir.Code.create v value offset size salt rest).run E.c s m = .touched
    · exact .inl touched
    right
    apply r3
    simp only [Ir.Code.run, big, miss, Bool.false_eq_true, ↓reduceIte] at touched ⊢
    simp only [static, big, ↓reduceIte] at plan
    rw [read_range_view, Base.read_miss ok rel3.base miss] at plan
    let range := Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)
    let init := m.memory.read (offset.eval E.c s.vars).toNat (size.eval E.c s.vars).toNat
    obtain ⟨child, w, resume, effect⟩ := create_invokes f3.msg
      { f3.toScene with memory := f3.memory.touch range.1 range.2 }
      (value.eval E.c s.vars) init (salt.map (·.eval E.c s.vars))
    rw [effect] at plan
    rw [rel3.base.msg] at effect
    refine Good.call (step_operate_invoke atom3 operation args3 (words_word _) plan)
      fun fuel outcome w' hans => ?_
    have noBudget (xs : List U256) : (createOp salt).budget xs = none := by
      cases salt <;> rfl
    rw [rel3.base.block, noBudget] at hans
    have short := create_short effect (answer_short hans) (after := w')
    obtain ⟨word, data, mem, mir⟩ :=
      calls.create m { f3.toScene with memory := f3.memory.touch range.1 range.2 }
        _ _ _ _ _ _ _ _ _ rel3.base.world effect hans
    let result := E.c.create (value.eval E.c s.vars) init (salt.map (·.eval E.c s.vars)) m
    have restBelow : ∀ e ∈ rest3, e.Below S3.table.size := fun e mem =>
      rel3.below e (by rw [stack3]; exact List.mem_append_right _ mem)
    have rel' := rel3.resume ok rest3 restBelow (d := .empty) (o := 0) (x := result.1)
      (Ir.Cells.hit_zero _ _)
      (f' := { f3 with
        toScene := (resume outcome w').2, pc := f3.pc + 1
        stack := .word (resume outcome w').1 :: (rest3.map (Entry.val ν3 back) ++ hidden.stack) })
      (m' := { result.2.2 with returned := result.2.1, memory := m.memory, heap := m.heap })
      (by simp only [mem, Memory.view_touch, write_of_size_zero _ _ (d := .empty) rfl])
      (write_of_size_zero _ _ rfl).symm rfl rfl (by simp [rel3.pc])
      (by simp only [word, result]) rfl data (by rw [← data]; exact short) (mirrors_recall mir _ _ _)
    have agree : Agree ν ν3 S.table.size := ext1.agree.trans ext3.agree ext1.grows
    have le : S.table.size ≤ S3.table.size := Nat.le_trans ext1.grows ext3.grows
    rcases read_tail ih hw (Reaches.refl _ _) rel' agree le sc recOk with t | g
    · exact absurd t touched
    · exact g

end Setting
end Omegyu.Compile.Emit.Check
