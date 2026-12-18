import Omegyu.Compile.Emit.Law.Num

/-!
# What a walk that succeeds says

`WalkOk`: from every frame that the walk's start describes (`Rel`), in a
scope of intermediate code that the walk's context describes (`Scoped`),
with the jumps it records landing as their landings' obligations say
(`RecOk`), the assembly runs as the code does (`Sim`).

A landing, a join point or a loop's head, has an obligation `T` that maps
the words of the stack the code owns there and the machine to the outcome
of jumping there; a procedure checked runs as its routine (`ProcOk`) and a
return lands as the code after the invocation runs (`BackOk`), with the
cells below the procedure's floor as the invocation left them, so that the
invoker knows them still.
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-- The word of a value; a label is none. -/
def valWord : Asm.Val → U256
  | .word w => w
  | .label _ => 0

/-- The arguments of a jump to a landing of `k` parameters: the words on
top of its stack, the last on top. -/
def argsOf (k : Nat) (vals : List Asm.Val) : List U256 := (vals.take k).reverse.map valWord

/-- What a jump to each landing does: from the words of the stack the code
owns there and the machine, the outcome. -/
abbrev Obligations := Nat → List Asm.Val → Ir.Machine → Ir.Outcome

theorem argsOf_words {ν : Nat → U256} {back : Label} {rest : List Entry} {ns : List Nat}
    {k : Nat} (top : rest.take k = ns.reverse.map .word) :
    argsOf k (rest.map (Entry.val ν back)) = ns.map ν := by
  simp only [argsOf, ← List.map_take, top, List.map_map, List.map_reverse, List.reverse_reverse]
  apply List.map_congr_left
  intro n _
  rfl

/-! ## Nodes under names

A proof that unfolds `Table.lit` or `Table.op` on concrete arguments makes
Lean evaluate their normalisation; these give the new node a name and an
equation instead. -/

theorem Sym.lit_split (S : Sym) (w : U256) :
    S.lit w = ({ S with table := (S.table.lit w).1 }, (S.table.lit w).2) := rfl

theorem Sym.op_split (S : Sym) (o : Op) (args : List Nat) :
    S.op o args = ({ S with table := (S.table.op o args).1 }, (S.table.op o args).2) := rfl

theorem Table.lit_named {F : Facts} {t : Table} {ν : Nat → U256} (models : t.Models F ν)
    (wf : t.WF) (w : U256) :
    ∃ t' i, t.lit w = (t', i) ∧ ∃ ν', Table.Step F t ν t' i w ν' :=
  ⟨_, _, rfl, Table.lit_step models wf w⟩

theorem Table.op_named {F : Facts} {t : Table} {ν : Nat → U256} (o : Op) (args : List Nat)
    {v : U256} (models : t.Models F ν) (wf : t.WF) (inside : ∀ a ∈ args, a < t.size)
    (computes : compute F.msg F.block o (args.map ν) = some v) :
    ∃ t' i, t.op o args = (t', i) ∧ ∃ ν', Table.Step F t ν t' i v ν' :=
  ⟨_, _, rfl, Table.op_step models wf inside computes⟩

namespace Setting

/-- A frame that a jump recorded as `r` lands with, at `pc`, under `ν`. -/
structure Lands (E : Setting) (back : Label) (hidden : Hidden) (r : Record) (pc : Nat)
    (ν : Nat → U256) (f : Asm.Frame) (m : Ir.Machine) : Prop where
  pc : f.pc = pc
  stack : f.stack = r.stack.map (Entry.val ν back) ++ hidden.stack
  under : E.Under hidden f
  counter : f.memory.view.loadWord E.cert.frame = ν r.heap
  heap : ν r.heap = BitVec.ofNat 256 (m.heap - E.cert.heapBase)
  cells : ∀ o n, (o, n) ∈ r.cells → E.prog.cell o = true ∧ f.memory.view.loadWord o = ν n
  base : E.Base f m

/-- A jump recorded as `r` lands at a label, and from every frame it lands
with, under words that agree with `ν₀` below `n₀`, runs as its landing's
obligation says. -/
def RecOk (E : Setting) (back : Label) (hidden : Hidden) (T : Obligations)
    (ν₀ : Nat → U256) (n₀ : Nat) (r : Record) : Prop :=
  ∃ pc, E.prog.target r.label = some pc ∧ ∀ ν f m, Agree ν₀ ν n₀ →
    E.Lands back hidden r pc ν f m → E.Sim f (T r.id (r.stack.map (Entry.val ν back)) m)

/-- A return to `bl` with `k` results over `hidden`, its cells below the
floor as they were, runs as `back` does. -/
def BackOk (E : Setting) (bl : Label) (hidden : Hidden) (k : Nat) (back : Ir.Target) :
    Prop :=
  ∃ pc, E.prog.target bl = some pc ∧ ∀ (f : Asm.Frame) (m : Ir.Machine) (rs : List U256),
    rs.length = k → f.pc = pc → f.stack = rs.reverse.map .word ++ hidden.stack →
    E.Under hidden f →
    f.memory.view.loadWord E.cert.frame = BitVec.ofNat 256 (m.heap - E.cert.heapBase) →
    E.Base f m → E.Sim f (back rs m)

/-- A procedure checked runs as its routine: entered with its arguments and
where to return, over what it does not own, whose floor is not above the
procedure's, it returns as the routine's `back` does, the cells below that
floor as it found them. -/
def ProcOk (E : Setting) (sm : Summary) (routine : Ir.Routine) : Prop :=
  ∃ pc, E.prog.target sm.entry = some pc ∧
    ∀ (args : List U256) (back : Ir.Target) (bl : Label) (hidden : Hidden)
      (f : Asm.Frame) (m : Ir.Machine),
    args.length = sm.params → E.BackOk bl hidden sm.results back → f.pc = pc →
    f.stack = .label bl :: (args.reverse.map .word ++ hidden.stack) →
    hidden.floor ≤ sm.floor → E.Under hidden f →
    f.memory.view.loadWord E.cert.frame = BitVec.ofNat 256 (m.heap - E.cert.heapBase) →
    (sm.fresh = true → BitVec.ofNat 256 (m.heap - E.cert.heapBase) = 0) →
    E.Base f m → E.Sim f (routine args back m)

/-- What the walk's context says of intermediate code's scope: the landings'
obligations are what jumping to the join points and continuing the loop do,
the procedures checked run as their routines, and returns as `back`. -/
structure Scoped (E : Setting) (ctx : Ctx) (s : Ir.Scope) (T : Obligations) (ν : Nat → U256)
    (n : Nat) (back : Label) (hidden : Hidden) : Prop where
  joins : ∀ j l, ctx.joins.lookup j = some l → l.id < ctx.landings ∧
    ∀ vals m, T l.id vals m = s.joins j (argsOf l.params vals) m
  loop : ∀ l, ctx.loop = some l → l.landing.id < ctx.landings ∧ l.index < n ∧
    ∀ (ws : List U256) (rest : List Asm.Val) m, ws.length + 1 = l.landing.params →
      rest.length = l.landing.height →
      T l.landing.id (ws.reverse.map .word ++ .word (ν l.index + 1) :: rest) m = s.next ws m
  procs : ∀ q sm, ctx.procs.lookup q = some (some sm) → E.ProcOk sm (s.procs q)
  results : ∀ k, ctx.results = some k → E.BackOk back hidden k s.back

/-- What a walk that succeeds says: from every frame its start describes, in
a scope its context describes, with its jumps landing well, the assembly
runs as the code does. -/
def WalkOk (E : Setting) (ctx : Ctx) (code : Ir.Code) (S : Sym) (recs : List Record) : Prop :=
  ∀ ν back hidden f m s T, E.Rel S ν back hidden f m s.vars →
    E.Scoped ctx s T ν S.table.size back hidden →
    (∀ r ∈ recs, E.RecOk back hidden T ν S.table.size r) → E.Sim f (code.run E.c s m)

theorem RecOk.mono {E : Setting} {back : Label} {hidden : Hidden} {T : Obligations}
    {ν ν' : Nat → U256} {n n' : Nat} {r : Record} (ok : E.RecOk back hidden T ν n r)
    (agree : Agree ν ν' n) (le : n ≤ n') : E.RecOk back hidden T ν' n' r := by
  obtain ⟨pc, target, good⟩ := ok
  exact ⟨pc, target, fun ν'' f m agree' lands =>
    good ν'' f m (agree.trans agree' le) lands⟩

theorem RecOk.reobligate {E : Setting} {back : Label} {hidden : Hidden} {T T' : Obligations}
    {ν : Nat → U256} {n : Nat} {r : Record} (ok : E.RecOk back hidden T ν n r)
    (same : T' r.id = T r.id) : E.RecOk back hidden T' ν n r := by
  obtain ⟨pc, target, good⟩ := ok
  exact ⟨pc, target, fun ν' f m agree lands => by rw [same]; exact good ν' f m agree lands⟩

theorem Scoped.mono {E : Setting} {ctx : Ctx} {s : Ir.Scope} {T : Obligations}
    {ν ν' : Nat → U256} {n n' : Nat} {back : Label} {hidden : Hidden}
    (sc : E.Scoped ctx s T ν n back hidden) (agree : Agree ν ν' n) (le : n ≤ n') :
    E.Scoped ctx s T ν' n' back hidden where
  joins := sc.joins
  loop := fun l get => by
    obtain ⟨fresh, lt, good⟩ := sc.loop l get
    refine ⟨fresh, Nat.lt_of_lt_of_le lt le, fun ws rest m len height => ?_⟩
    rw [agree _ lt]
    exact good ws rest m len height
  procs := sc.procs
  results := sc.results

theorem Scoped.revars {E : Setting} {ctx : Ctx} {s : Ir.Scope} {T : Obligations}
    {ν : Nat → U256} {n : Nat} {back : Label} {hidden : Hidden}
    (sc : E.Scoped ctx s T ν n back hidden) (vars : Ir.Vars) :
    E.Scoped ctx { s with vars } T ν n back hidden :=
  ⟨sc.joins, sc.loop, sc.procs, sc.results⟩

/-- A walk that succeeds, applied where the assembly runs on to its start,
under words that agree with `ν` below `n`. -/
theorem WalkOk.apply {E : Setting} {ctx : Ctx} {code : Ir.Code} {S' : Sym} {recs' : List Record}
    (w : E.WalkOk ctx code S' recs') {ν ν' : Nat → U256} {n : Nat} {back : Label}
    {hidden : Hidden} {f f' : Asm.Frame} {m : Ir.Machine} {s : Ir.Scope}
    {T : Obligations} (reach : E.Reaches f f') (rel : E.Rel S' ν' back hidden f' m s.vars)
    (agree : Agree ν ν' n) (le : n ≤ S'.table.size) (sc : E.Scoped ctx s T ν n back hidden)
    (recOk : ∀ r ∈ recs', E.RecOk back hidden T ν n r) : E.Sim f (code.run E.c s m) :=
  reach.sim (w ν' back hidden f' m s T rel (sc.mono agree le)
    fun r mem => (recOk r mem).mono agree le)

/-- `Base` reads only the scene, the message and the block. -/
theorem Base.reframe {E : Setting} {f f' : Asm.Frame} {m : Ir.Machine} (base : E.Base f m)
    (scene : f'.toScene = f.toScene) (msg : f'.msg = f.msg) (block : f'.block = f.block) :
    E.Base f' m where
  msg := msg.trans base.msg
  block := block.trans base.block
  memory := by rw [show f'.memory = f.memory from congrArg Scene.memory scene]; exact base.memory
  heap := base.heap
  returned := by
    rw [show f'.returndata = f.returndata from congrArg Scene.returndata scene]
    exact base.returned
  short := base.short
  world := by rw [show f'.world = f.world from congrArg Scene.world scene]; exact base.world

/-! ## Variables -/

theorem get?_insert (t : Std.TreeMap Ir.Var Nat) (v n u : Ir.Var) :
    (t.insert v n).get? u = if v = u then some n else t.get? u := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Std.TreeMap.get?_eq_getElem?]
  simp

theorem VarsOk.bind {E : Setting} {S : Sym} {ν : Nat → U256} {vars : Ir.Vars}
    (ok : E.VarsOk S ν vars) {v : Ir.Var} {n : Nat} (lt : n < S.table.size) :
    E.VarsOk (S.bind v n) ν (vars.set v (ν n)) := fun u k get => by
  simp only [Sym.bind, get?_insert] at get
  by_cases same : v = u
  · subst same
    simp only [↓reduceIte, Option.some.injEq] at get
    subst get
    exact ⟨lt, by simp [Ir.Vars.set]⟩
  · simp only [same, ↓reduceIte] at get
    obtain ⟨lt', value⟩ := ok u k get
    exact ⟨lt', by simp only [Ir.Vars.set, Ne.symm same, ↓reduceIte]; exact value⟩

theorem VarsOk.bindAll {E : Setting} {ν : Nat → U256} :
    ∀ {S : Sym} {vars : Ir.Vars} (vs : List Ir.Var) (ns : List Nat), E.VarsOk S ν vars →
      (∀ n ∈ ns, n < S.table.size) → vs.length = ns.length →
      E.VarsOk (S.bindAll vs ns) ν (vars.bind vs (ns.map ν))
  | S, vars, [], [], ok, _, _ => by simpa [Sym.bindAll, Ir.Vars.bind] using ok
  | S, vars, v :: vs, n :: ns, ok, lt, len => by
    have step := ok.bind (v := v) (lt n (List.mem_cons_self))
    have rest := VarsOk.bindAll (S := S.bind v n) vs ns step
      (fun k mem => lt k (List.mem_cons_of_mem _ mem)) (by simpa using len)
    simpa [Sym.bindAll, Sym.bind, Ir.Vars.bind, List.zip_cons_cons, List.foldl_cons] using rest
  | _, _, [], _ :: _, _, _, len => by cases len
  | _, _, _ :: _, [], _, _, len => by cases len

theorem Rel.revars {E : Setting} {S S' : Sym} {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars vars' : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) (same : S' = { S with vars := S'.vars })
    (ok : E.VarsOk S' ν vars') : E.Rel S' ν back hidden f m vars' := by
  rw [same] at ok ⊢
  exact { rel with vars := ok }

end Setting

end Omegyu.Compile.Emit.Check
