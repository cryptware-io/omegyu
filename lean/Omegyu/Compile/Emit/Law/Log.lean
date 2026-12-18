import Omegyu.Compile.Emit.Law.Outside

/-!
# Effects: events

`walk_log` proves `WalkOk` for an event: its data, which touches no cell,
is read from the same bytes in the frame and in the machine of intermediate
code, and the world after it, with the event appended, is the one the
machine with the event prepended mirrors.  In a static call the event
faults, an end `Ends` allows.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| the topics are checked in reverse | `walk_log_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

theorem walk_log_inv {p : Prog} {ctx : Ctx} {topics : List Ir.Expr} {offset size : Ir.Expr}
    {rest : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.log topics offset size rest) S = .ok recs) :
    ∃ (lt : topics.length < 5) (S1 : Sym) (ns : List Nat) (S2 : Sym),
      nums p.cert.runtimeSize S (offset :: size :: topics) = .ok (S1, ns) ∧
      effect p S1 (.log ⟨topics.length, lt⟩) ns = .ok S2 ∧
      walk p ctx rest S2 = .ok recs := by
  rw [walk] at h
  split at h
  · rename_i lt
    obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
    obtain ⟨S2, he, h⟩ := bind_eq_ok h
    exact ⟨lt, S1, ns, S2, hns, he, h⟩
  · cases h

theorem log_plan (k : Fin 5) (msg : Message) (block : Block) (s : Scene) (a n : U256)
    (topics : List U256) :
    (Op.log k).plan msg block s (a :: n :: topics) =
      if msg.static then .fault .staticWrite
      else
        .reach [Memory.range a n] fun _ =>
          .next []
            { s with
              memory := s.memory.touch (Memory.range a n).1 (Memory.range a n).2
              world :=
                { s.world with
                  logs := s.world.logs.push
                    { address := msg.self, topics
                      data := s.memory.read (Memory.range a n).1 (Memory.range a n).2 } } } :=
  rfl

/-- The world with an event of `self` appended mirrors the machine with it
prepended. -/
theorem mirrors_log {self : Address} {m : Ir.Machine} {w : World} (mir : Mirrors self m w)
    (topics : List U256) (data : ByteArray) :
    Mirrors self { m with logs := ⟨topics, data⟩ :: m.logs }
      { w with logs := w.logs.push { address := self, topics, data } } where
  storage := fun k => (Mirrors.storage mir k :)
  transient := fun k => (Mirrors.transient mir k :)
  balance := fun a => (Mirrors.balance mir a :)
  nonce := (Mirrors.nonce mir :)
  code := (Mirrors.code mir :)
  present := (Mirrors.present mir :)
  storageOf := (Mirrors.storageOf mir :)
  transientOf := (Mirrors.transientOf mir :)
  logsOf := by simp [Array.toList_push, List.filter_append, Mirrors.logsOf mir]
  logs := by
    have h := (Mirrors.logs mir :)
    simp [Array.toList_push, List.filter_append, h]

namespace Setting

/-- An event: the bytes of memory and the topics as the machine of
intermediate code has them, or, in a static call, a fault. -/
theorem walk_log {E : Setting} (ok : E.Ok) {ctx : Ctx} {topics : List Ir.Expr}
    {offset size : Ir.Expr} {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.log topics offset size rest) S = .ok recs) :
    E.WalkOk ctx (.log topics offset size rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨lt, S1, ns, S2, hns, he, hw⟩ := walk_log_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ :=
    nums_sound ok (offset :: size :: topics) hns rel.models rel.wf rel.vars
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, _, _, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound ok he (rel.retable ext1)
  have vals : ns.map ν3 =
      offset.eval E.c s.vars :: size.eval E.c s.vars :: topics.map (·.eval E.c s.vars) := by
    refine (List.map_congr_left fun n mem => ext3.value (lt1 n mem)).trans ?_
    simpa using val1
  have agree : Agree ν ν3 S.table.size := ext1.agree.trans ext3.agree ext1.grows
  have le : S.table.size ≤ S3.table.size := Nat.le_trans ext1.grows ext3.grows
  have restBelow : ∀ e ∈ rest3, e.Below S3.table.size := fun e mem =>
    rel3.below e (by rw [stack3]; exact List.mem_append_right _ mem)
  have msg := rel3.base.msg
  rw [vals] at args3
  let o := (offset.eval E.c s.vars).toNat
  let n := (size.eval E.c s.vars).toNat
  -- An event whose data touches a cell is `touched`.
  by_cases hit : Ir.Cells.hit E.c.cells o n = true
  · left
    simp only [Ir.Code.run, o, n] at hit ⊢
    simp only [hit, ↓reduceIte]
  have miss : Ir.Cells.hit E.c.cells o n = false := by simpa using hit
  have plan := log_plan ⟨topics.length, lt⟩ f3.msg f3.block f3.toScene (offset.eval E.c s.vars)
    (size.eval E.c s.vars) (topics.map (·.eval E.c s.vars))
  by_cases static : f3.msg.static = true
  · right
    apply r3
    simp only [static, ↓reduceIte] at plan
    exact Good.staticWrite (step_operate_fault atom3 rfl args3 (words_word _) plan)
      (by rw [← msg]; exact static)
  · simp only [static, Bool.false_eq_true, ↓reduceIte] at plan
    have step := step_operate atom3 rfl args3 (words_word _) plan
    have data : f3.toScene.memory.read
        (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).1
        (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).2 = m.memory.read o n :=
      (read_range_view _ _ _).trans (Base.read_miss ok rel3.base miss)
    have run : (Ir.Code.log topics offset size rest).run E.c s m =
        rest.run E.c s { m with logs := ⟨topics.map (·.eval E.c s.vars), m.memory.read o n⟩ ::
          m.logs } := by
      simp only [Ir.Code.run, o, n] at miss ⊢
      simp only [miss, Bool.false_eq_true, ↓reduceIte]
    rw [run]
    refine (ih _ _ hw).apply (r3.trans (Reaches.step step))
      (rel3.rescene rest3 (S3.pc + 1) restBelow ?_ rfl rfl rfl (by simp [rel3.pc]) (by simp)
        rfl rfl rfl ?_) agree le sc recOk
    · exact Memory.view_touch _ _ _
    · rw [data]
      simp only [msg]
      exact mirrors_log rel3.base.world _ _

end Setting

end Omegyu.Compile.Emit.Check
