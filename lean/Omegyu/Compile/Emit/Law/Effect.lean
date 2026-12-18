import Omegyu.Compile.Emit.Law.Walk

/-!
# Effects: storage

`effect_sound`: the walk of an effect reaches, from where it was, the
operation it expects with the operands it compared on top of the stack.
`walk_sload` and `walk_sstore` prove `WalkOk` for reads and writes of
storage, persistent and transient: the word read is the one the machine of
intermediate code holds, the world written is the one it mirrors, and a
write in a static call faults, an end `Ends` allows.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `effect` does not compare the operands it finds with those expected | `effect_inv` |
| the walk checks a read of transient storage as `SLOAD` | `walk_sload_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-! ## Effects reached -/

theorem words_eq : ∀ {es : List Entry} {ns : List Nat}, words es = some ns → es = ns.map .word
  | [], ns, h => by simp [words] at h; subst h; rfl
  | .word n :: es, ns, h => by
    simp only [words, Option.map_eq_some_iff] at h
    obtain ⟨ns', h', rfl⟩ := h
    simp [words_eq h']
  | .label _ :: _, _, h => by simp [words] at h
  | .back :: _, _, h => by simp [words] at h

theorem operation_inv {p : Prog} {S S' : Sym} {o : Op} {ns : List Nat}
    (h : operation p S o = .ok (ns, S')) :
    ∃ rest, p.atoms[S.pc]? = some (.op o) ∧ S.stack = ns.map .word ++ rest ∧
      ns.length = o.takes ∧ S' = { S with stack := rest, pc := S.pc + 1 } := by
  by_cases atom : p.atoms[S.pc]? = some (.op o)
  · simp only [operation, atom, BEq.rfl, ↓reduceIte] at h
    cases args : operands? o.takes S.stack with
    | none => simp only [args] at h; cases h
    | some pr =>
      obtain ⟨as, rest⟩ := pr
      cases ws : words as with
      | none => simp only [args, ws] at h; cases h
      | some ws' =>
        simp only [args, ws] at h
        cases h
        obtain ⟨parts, len⟩ := operands_parts args
        have := words_eq ws
        subst this
        exact ⟨rest, atom, parts.symm, by simpa using len, rfl⟩
  · have no : (p.atoms[S.pc]? == some (.op o)) = false := by simpa using atom
    simp only [operation, no] at h
    cases h

theorem effect_inv {p : Prog} {S S' : Sym} {o : Op} {xs : List Nat}
    (h : effect p S o xs = .ok S') :
    ∃ S1 rest, advance p false p.fuel S = .ok S1 ∧ p.atoms[S1.pc]? = some (.op o) ∧
      S1.stack = xs.map .word ++ rest ∧ xs.length = o.takes ∧
      S' = { S1 with stack := rest, pc := S1.pc + 1 } := by
  unfold effect at h
  obtain ⟨S1, adv, h⟩ := bind_eq_ok h
  obtain ⟨⟨ns, S2⟩, op, h⟩ := bind_eq_ok h
  obtain ⟨rest, atom, stack, takes, rfl⟩ := operation_inv op
  by_cases agree : (ns == xs) = true
  · simp only [agree, ↓reduceIte] at h
    cases h
    have eq := beq_iff_eq.mp agree
    subst ns
    exact ⟨S1, rest, adv, atom, stack, takes, rfl⟩
  · simp only [agree] at h
    cases h

namespace Setting

/-- An effect's operation reached from where the walk was, its operands on
top of the stack. -/
theorem effect_sound {E : Setting} (ok : E.Ok) {S S' : Sym} {o : Op} {xs : List Nat}
    (h : effect E.prog S o xs = .ok S') {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) :
    ∃ S1 rest ν1 f1, E.Reaches f f1 ∧ E.Rel S1 ν1 back hidden f1 m vars ∧
      Table.Ext E.facts S.table ν S1.table ν1 ∧ S1.vars = S.vars ∧ S1.heap = S.heap ∧
      E.program.atoms[f1.pc]? = some (.op o) ∧ S1.stack = xs.map .word ++ rest ∧
      xs.length = o.takes ∧ S' = { S1 with stack := rest, pc := S1.pc + 1 } ∧
      operands? o.takes f1.stack =
        some ((xs.map ν1).map .word, rest.map (Entry.val ν1 back) ++ hidden.stack) := by
  obtain ⟨S1, rest, adv, atom, stack, takes, rfl⟩ := effect_inv h
  obtain ⟨ν1, f1, r1, rel1, ext1, vars1, heap1⟩ := advance_sound ok false _ adv rel
  refine ⟨S1, rest, ν1, f1, r1, rel1, ext1, vars1, heap1, program_atom rel1.pc atom, stack, takes,
    rfl, ?_⟩
  rw [rel1.stack, stack]
  have inner : operands? o.takes (xs.map Entry.word ++ rest) = some (xs.map .word, rest) := by
    unfold operands?
    rw [← takes]
    simp
  have := operands_map (Entry.val ν1 back) hidden.stack inner
  simpa [List.map_append, List.map_map, Function.comp_def, Entry.val] using this

end Setting

/-! ## The world as storage changes it -/

theorem account_sstore (w : World) (a : Address) (k v : U256) (b : Address) :
    (w.sstore a k v).account b =
      if a = b then { w.account a with storage := (w.account a).storage.insert k v }
      else w.account b := by
  simp only [World.account, World.sstore, Std.TreeMap.getD_insert, Std.LawfulEqCmp.compare_eq_iff_eq]

theorem mirrors_sstore {self : Address} {m : Ir.Machine} {w : World} (mir : Mirrors self m w)
    (k v : U256) :
    Mirrors self (m.put .persistent k v)
      (w.sstore self k v) := by
  simp only [Ir.Machine.put]
  refine ⟨fun key => ?_, fun key => Mirrors.transient mir key, fun a => ?_, fun a => ?_,
    fun a => ?_, fun a => ?_, fun a ha k => ?_,
    (Mirrors.transientOf mir :), (Mirrors.logsOf mir :), (Mirrors.logs mir :)⟩
  · simp only [World.sload, account_sstore, ↓reduceIte, Std.TreeMap.getD_insert,
      Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases e : k = key
    · subst e; simp
    · simp only [e, ↓reduceIte, Ne.symm e]
      exact Mirrors.storage mir key
  · rw [account_sstore]
    split
    · rename_i e; subst e; exact Mirrors.balance mir self
    · exact Mirrors.balance mir a
  · rw [account_sstore]
    split
    · rename_i e; subst e; exact Mirrors.nonce mir self
    · exact Mirrors.nonce mir a
  · rw [account_sstore]
    split
    · rename_i e; subst e; exact Mirrors.code mir self
    · exact Mirrors.code mir a
  · by_cases e : a = self
    · subst a; simp [World.sstore]
    · simp [World.sstore, e, Ne.symm e, Mirrors.present mir]
  · simp only [World.sload, account_sstore, Ne.symm ha, ↓reduceIte]
    exact Mirrors.storageOf mir a ha k

theorem mirrors_tstore {self : Address} {m : Ir.Machine} {w : World} (mir : Mirrors self m w)
    (k v : U256) :
    Mirrors self (m.put .transient k v)
      (w.tstore self k v) := by
  simp only [Ir.Machine.put]
  refine ⟨fun key => Mirrors.storage mir key, fun key => ?_, fun a => Mirrors.balance mir a,
    (Mirrors.nonce mir :), (Mirrors.code mir :), (Mirrors.present mir :), (Mirrors.storageOf mir :), ?_,
    (Mirrors.logsOf mir :), (Mirrors.logs mir :)⟩
  case refine_2 =>
    intro a ha key
    simp only [World.tload, World.tstore, Std.TreeMap.getD_insert,
      Std.LawfulEqCmp.compare_eq_iff_eq, Prod.mk.injEq,
      Ne.symm ha, false_and, ↓reduceIte]
    exact Mirrors.transientOf mir a ha key
  simp only [World.tload, World.tstore, Std.TreeMap.getD_insert,
      Std.LawfulEqCmp.compare_eq_iff_eq, Prod.mk.injEq,
    true_and]
  by_cases e : k = key
  · subst e; simp
  · simp only [e, ↓reduceIte, Ne.symm e]
    exact Mirrors.transient mir key

/-! ## Operations that leave a word -/

theorem words_word : ∀ ws : List U256, Asm.Val.words (ws.map .word) = some ws
  | [] => rfl
  | w :: ws => by simp [Asm.Val.words, words_word ws]

theorem effectResult_inv {p : Prog} {S S' : Sym} {o : Op} {xs : List Nat} {n : Nat}
    (h : effectResult p S o xs = .ok (S', n)) :
    ∃ S2, effect p S o xs = .ok S2 ∧ n = S2.table.size ∧
      S' = { S2 with table := S2.table.atom.1, stack := .word S2.table.size :: S2.stack } := by
  unfold effectResult at h
  obtain ⟨S2, e, h⟩ := bind_eq_ok h
  cases h
  exact ⟨S2, e, rfl, rfl⟩

namespace Setting

/-- An operation that reads a word and leaves the scene as it is. -/
theorem Rel.result {E : Setting} {S : Sym} {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) {o : Op} {xs : List Nat} {rest : List Entry}
    (atom : E.program.atoms[f.pc]? = some (.op o)) (kind : o.kind = .operation)
    (stack : S.stack = xs.map .word ++ rest)
    (args : operands? o.takes f.stack =
      some ((xs.map ν).map .word, rest.map (Entry.val ν back) ++ hidden.stack))
    {x : U256}
    (plan : o.plan f.msg f.block f.toScene (xs.map ν) = .reach [] fun _ => .next [x] f.toScene) :
    ∃ f', Asm.step .unbounded E.program f = .next f' ∧
      E.Rel { S with table := S.table.atom.1, stack := .word S.table.size :: rest, pc := S.pc + 1 }
        (upd ν S.table.size x) back hidden f' m vars := by
  have step := step_operate atom kind args (words_word _) plan
  refine ⟨_, step, ?_⟩
  have st := Table.atom_step rel.models rel.wf x
  have restBelow : ∀ e ∈ rest, e.Below S.table.size := fun e mem =>
    rel.below e (by rw [stack]; exact List.mem_append_right _ mem)
  exact rel.pushWord st.ext st.lt rest restBelow rfl rfl rfl rfl rfl (by rw [rel.pc])
    (by simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        rw [st.value])

theorem sload_plan (msg : Message) (block : Block) (s : Scene) (a : U256) :
    Op.sload.plan msg block s [a] = .reach [] fun _ => .next [s.world.sload msg.self a] s := rfl

theorem tload_plan (msg : Message) (block : Block) (s : Scene) (a : U256) :
    Op.tload.plan msg block s [a] = .reach [] fun _ => .next [s.world.tload msg.self a] s := rfl

end Setting

theorem walk_sload_inv {p : Prog} {ctx : Ctx} {v : Ir.Var} {region : Region} {key : Ir.Expr}
    {rest : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.sload v region key rest) S = .ok recs) :
    ∃ S1 k S2 n, num p.cert.runtimeSize S key = .ok (S1, k) ∧
      effectResult p S1 (if region == .persistent then .sload else .tload) [k] = .ok (S2, n) ∧
      walk p ctx rest (S2.bind v n) = .ok recs := by
  rw [walk] at h
  obtain ⟨⟨S1, k⟩, hk, h⟩ := bind_eq_ok h
  obtain ⟨⟨S2, n⟩, hn, h⟩ := bind_eq_ok h
  exact ⟨S1, k, S2, n, hk, hn, h⟩

namespace Setting

/-- A read of storage: the word the world holds, which the machine of
intermediate code holds. -/
theorem walk_sload {E : Setting} (ok : E.Ok) {ctx : Ctx} {v : Ir.Var} {region : Region}
    {key : Ir.Expr} {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record} (h : walk E.prog ctx (.sload v region key rest) S = .ok recs) :
    E.WalkOk ctx (.sload v region key rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, k, S2, n, hk, hn, hw⟩ := walk_sload_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := num_sound ok key hk rel.models rel.wf rel.vars
  obtain ⟨S2', e, rfl, rfl⟩ := effectResult_inv hn
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, vars3, heap3, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound ok e (rel.retable ext1)
  have kval : ν3 k = key.eval E.c s.vars := (ext3.value lt1).trans val1
  have msg := rel3.base.msg
  -- The word read, as the machine of intermediate code holds it.
  let x : U256 := match region with
    | .persistent => m.storage (key.eval E.c s.vars)
    | .transient => m.transient (key.eval E.c s.vars)
  have reads : ∃ f4, Asm.step .unbounded E.program f3 = .next f4 ∧
      E.Rel
        { S3 with
          table := S3.table.atom.1, stack := .word S3.table.size :: rest3, pc := S3.pc + 1 }
        (upd ν3 S3.table.size x) back hidden f4 m s.vars := by
    cases region with
    | persistent =>
      simp only [show (Region.persistent == Region.persistent) = true from rfl, ↓reduceIte]
        at atom3 args3
      have plan := sload_plan f3.msg f3.block f3.toScene (ν3 k)
      rw [show f3.toScene.world.sload f3.msg.self (ν3 k) = x by
        rw [msg, kval]; exact Mirrors.storage rel3.base.world _] at plan
      exact rel3.result atom3 rfl stack3 args3 plan
    | transient =>
      simp only [show (Region.transient == Region.persistent) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at atom3 args3
      have plan := tload_plan f3.msg f3.block f3.toScene (ν3 k)
      rw [show f3.toScene.world.tload f3.msg.self (ν3 k) = x by
        rw [msg, kval]; exact Mirrors.transient rel3.base.world _] at plan
      exact rel3.result atom3 rfl stack3 args3 plan
  obtain ⟨f4, step, rel4⟩ := reads
  have lt : S3.table.size < S3.table.atom.1.size := by rw [Table.atom_size]; omega
  have rel5 := rel4.revars
    (S' := ({ S3 with
              table := S3.table.atom.1, stack := .word S3.table.size :: rest3
              pc := S3.pc + 1 } : Sym).bind v S3.table.size)
    (vars' := s.vars.set v x) rfl (by
      have := VarsOk.bind (E := E) (v := v) rel4.vars lt
      rwa [upd_self] at this)
  have agree : Agree ν (upd ν3 S3.table.size x) S.table.size :=
    ((ext1.agree.trans ext3.agree ext1.grows).trans (agree_upd ν3 x (Nat.le_refl _))
      (Nat.le_trans ext1.grows ext3.grows))
  have le : S.table.size ≤ S3.table.atom.1.size := by
    rw [Table.atom_size]; have := Nat.le_trans ext1.grows ext3.grows; omega
  have run : (Ir.Code.sload v region key rest).run E.c s m =
      rest.run E.c { s with vars := s.vars.set v x } m := by
    cases region <;> rfl
  rw [run]
  exact (ih _ _ hw).apply (r3.trans (Reaches.step step)) rel5 agree le (sc.revars _) recOk

end Setting

/-- An atom that runs an operation on words and faults. -/
theorem step_operate_fault {P : Asm.Program} {f : Asm.Frame} {o : Op}
    (atom : P.atoms[f.pc]? = some (.op o)) (kind : o.kind = .operation) {vs rest : List Asm.Val}
    (args : operands? o.takes f.stack = some (vs, rest)) {ws : List U256}
    (words : Asm.Val.words vs = some ws) {fault : Fault}
    (plan : o.plan f.msg f.block f.toScene ws = .fault fault) :
    Asm.step .unbounded P f = .halt (.failed fault) := by
  simp only [Asm.step, atom, kind, Asm.Frame.operate, args, words, plan, Limits.perform]

theorem walk_sstore_inv {p : Prog} {ctx : Ctx} {region : Region} {key value : Ir.Expr}
    {rest : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.sstore region key value rest) S = .ok recs) :
    ∃ S1 ns S2, nums p.cert.runtimeSize S [key, value] = .ok (S1, ns) ∧
      effect p S1 (if region == .persistent then .sstore else .tstore) ns = .ok S2 ∧
      walk p ctx rest S2 = .ok recs := by
  rw [walk] at h
  obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
  obtain ⟨S2, he, h⟩ := bind_eq_ok h
  exact ⟨S1, ns, S2, hns, he, h⟩

namespace Setting

/-- The walk's state after an operation that changes the world, which a
machine of intermediate code with the same memory mirrors. -/
theorem Rel.reworld {E : Setting} {S : Sym} {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) (stack : List Entry) (pc : Nat)
    (below : ∀ e ∈ stack, e.Below S.table.size) {f' : Asm.Frame} {m' : Ir.Machine}
    (memory : f'.memory = f.memory) (returned : f'.returndata = f.returndata)
    (msg : f'.msg = f.msg) (block : f'.block = f.block) (pc' : f'.pc = pc)
    (stack' : f'.stack = stack.map (Entry.val ν back) ++ hidden.stack)
    (mmemory : m'.memory = m.memory) (mheap : m'.heap = m.heap)
    (mreturned : m'.returned = m.returned) (world : Mirrors E.msg.self m' f'.world) :
    E.Rel { S with stack, pc } ν back hidden f' m' vars where
  models := rel.models
  wf := rel.wf
  base :=
    { msg := msg.trans rel.base.msg, block := block.trans rel.base.block
      memory := by rw [memory, mmemory]; exact rel.base.memory
      heap := by rw [mheap]; exact rel.base.heap
      returned := by rw [returned, mreturned]; exact rel.base.returned
      short := by rw [mreturned]; exact rel.base.short
      world := world }
  pc := pc'
  stack := stack'
  floor := rel.floor
  under := rel.under.reframe fun _ _ _ => by rw [memory]
  below := below
  vars := rel.vars
  counterBelow := rel.counterBelow
  counter := by rw [memory]; exact rel.counter
  heapBelow := rel.heapBelow
  heap := by rw [mheap]; exact rel.heap
  cells := by rw [memory]; exact rel.cells

theorem sstore_plan (msg : Message) (block : Block) (s : Scene) (a w : U256) :
    Op.sstore.plan msg block s [a, w] =
      if msg.static then .fault .staticWrite
      else .reach [] fun _ => .next [] { s with world := s.world.sstore msg.self a w } := rfl

theorem tstore_plan (msg : Message) (block : Block) (s : Scene) (a w : U256) :
    Op.tstore.plan msg block s [a, w] =
      if msg.static then .fault .staticWrite
      else .reach [] fun _ => .next [] { s with world := s.world.tstore msg.self a w } := rfl

/-- A frame that faults on a write in a static call is good for every
outcome. -/
theorem Good.staticWrite {E : Setting} {f : Asm.Frame} {o : Ir.Outcome}
    (h : Asm.step .unbounded E.program f = .halt (.failed .staticWrite))
    (static : E.msg.static = true) : E.Good f o :=
  Good.halted h (fun _ no => by cases no) (.inr (.inr ⟨static, .inl rfl, rfl⟩))

/-- A write of storage: the world written as the machine of intermediate
code, or, in a static call, a fault. -/
theorem walk_sstore {E : Setting} (ok : E.Ok) {ctx : Ctx} {region : Region}
    {key value : Ir.Expr} {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.sstore region key value rest) S = .ok recs) :
    E.WalkOk ctx (.sstore region key value rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ns, S2, hns, he, hw⟩ := walk_sstore_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := nums_sound ok [key, value] hns rel.models rel.wf rel.vars
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, _, _, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound ok he (rel.retable ext1)
  have vals : ns.map ν3 = [key.eval E.c s.vars, value.eval E.c s.vars] := by
    refine (List.map_congr_left fun n mem => ext3.value (lt1 n mem)).trans ?_
    exact val1
  have agree : Agree ν ν3 S.table.size := ext1.agree.trans ext3.agree ext1.grows
  have le : S.table.size ≤ S3.table.size := Nat.le_trans ext1.grows ext3.grows
  have restBelow : ∀ e ∈ rest3, e.Below S3.table.size := fun e mem =>
    rel3.below e (by rw [stack3]; exact List.mem_append_right _ mem)
  have msg := rel3.base.msg
  rw [vals] at args3
  -- A static call faults; otherwise the world is written.
  by_cases static : f3.msg.static = true
  · right
    apply r3
    cases region with
    | persistent =>
      simp only [show (Region.persistent == Region.persistent) = true from rfl, ↓reduceIte]
        at atom3 args3
      have plan := sstore_plan f3.msg f3.block f3.toScene (key.eval E.c s.vars)
        (value.eval E.c s.vars)
      simp only [static, ↓reduceIte] at plan
      exact Good.staticWrite (step_operate_fault atom3 rfl args3 (words_word _) plan)
        (by rw [← msg]; exact static)
    | transient =>
      simp only [show (Region.transient == Region.persistent) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at atom3 args3
      have plan := tstore_plan f3.msg f3.block f3.toScene (key.eval E.c s.vars)
        (value.eval E.c s.vars)
      simp only [static, ↓reduceIte] at plan
      exact Good.staticWrite (step_operate_fault atom3 rfl args3 (words_word _) plan)
        (by rw [← msg]; exact static)
  · simp only [Bool.not_eq_true] at static
    cases region with
    | persistent =>
      simp only [show (Region.persistent == Region.persistent) = true from rfl, ↓reduceIte]
        at atom3 args3
      have plan := sstore_plan f3.msg f3.block f3.toScene (key.eval E.c s.vars)
        (value.eval E.c s.vars)
      simp only [static, Bool.false_eq_true, ↓reduceIte] at plan
      have step := step_operate atom3 rfl args3 (words_word _) plan
      exact (ih _ _ hw).apply (r3.trans (Reaches.step step))
        (rel3.reworld rest3 (S3.pc + 1) restBelow
          (m' := m.put .persistent (key.eval E.c s.vars) (value.eval E.c s.vars))
          rfl rfl rfl rfl (by simp [rel3.pc]) rfl rfl rfl rfl
          (by simp only [msg]; exact mirrors_sstore rel3.base.world _ _))
        agree le sc recOk
    | transient =>
      simp only [show (Region.transient == Region.persistent) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at atom3 args3
      have plan := tstore_plan f3.msg f3.block f3.toScene (key.eval E.c s.vars)
        (value.eval E.c s.vars)
      simp only [static, Bool.false_eq_true, ↓reduceIte] at plan
      have step := step_operate atom3 rfl args3 (words_word _) plan
      exact (ih _ _ hw).apply (r3.trans (Reaches.step step))
        (rel3.reworld rest3 (S3.pc + 1) restBelow
          (m' := m.put .transient (key.eval E.c s.vars) (value.eval E.c s.vars))
          rfl rfl rfl rfl (by simp [rel3.pc]) rfl rfl rfl rfl
          (by simp only [msg]; exact mirrors_tstore rel3.base.world _ _))
        agree le sc recOk

end Setting

end Omegyu.Compile.Emit.Check
