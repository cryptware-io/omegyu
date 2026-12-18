import Omegyu.Compile.Law.Lower.Monad
import Omegyu.Compile.Law.Lower.Spec
import Omegyu.Ir.Law.Free

/-!
# Simulating statements in continuation style

A setting fixes what a proof about lowered code is about: the source's
context and the intermediate code's, the layout and the hashes assumed to
separate, the bound `lo` of scratch memory, and how the code must end when
its source goes on (`ok`).

`Runs Γ scratch code R`: from any scope whose variables give the words of
each source variable of `Γ` its value (`Env`) and any machine that
represents a state, the code ends as `R` of that state says (`Final`),
when its scratch memory ends by `lo`.  `UseOk Γ g use K`: a continuation
that, given the words of a value from any later state of the translation,
makes code that goes on as `K` does with the value.  A value the code has
computed is a source variable of `Γ` from then on, so a later step knows
the words of every earlier one.

`Retains` composes across steps. `Active` requires each target to work in
any later machine that preserves the values represented now.

Mutations checked on isolated copies of the scope and memory laws.
Using only the end of scratch as the floor breaks `cells_le_floor`.
Using only the end of the guarded cells breaks `scratch_le_floor`.
Decoding from the scratch bound breaks the heap premise in `decodeOk_of`.
Replacing the conclusion of `Retains` by `True` breaks `Retains.env`.
Shifting each write in `storedAt` one byte forward breaks
`storedAt_outside`. Inserting a write of zero at address 96 before
a jump or a loop continuation breaks `jump_ok` or `loop_ok` respectively.
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- What a proof about lowered code is about. -/
structure Setting where
  ctx : Context
  c : Ir.Context
  facts : Facts ctx c
  input : ctx.input = c.calldata
  small : c.calldata.size < 2 ^ 64
  l : Layout
  used : Slot.Footprint
  /-- Where scratch memory must end. -/
  lo : Nat
  β : Type
  /-- How code ends when its source goes on with a value and a state. -/
  ok : Ir.Outcome → β → State → Prop
  /-- Memory a guard protects is at `lo` or above. -/
  guard : ∀ cells, c.cells = some cells → lo ≤ cells.lo
  /-- Hashes separate on the inputs used and avoid the layout's slots. -/
  separates : Hash.Separates keccakWords used l
  /-- How other accounts are represented and answer calls. -/
  models : Models ctx.self
  empty : EmptyReply ctx.tx c.call
  /-- What the join points and the loop of the scopes code runs in do. -/
  scope : (Ir.Join → Ir.Target) → Ir.Target → Ir.Machine → Prop := fun _ _ _ => True
  /-- `scope` asks nothing of the join points from `joins` on. -/
  joins : Nat := 0
  bounded : ∀ J J' N m, (∀ k < joins, J k = J' k) → scope J N m → scope J' N m := by
    intro _ _ _ _ _ held; exact held

/-- Expressions that read variables below `n` only. -/
def Reads (n : Nat) (ws : List Ir.Expr) : Prop := ∀ w ∈ ws, ∀ v ∈ w.free, v < n

/-- Source variables whose words read variables below `n` only. -/
def Below (Γ : Pairs Ty.denote Words) (n : Nat) : Prop := ∀ p ∈ Γ, Reads n p.2.2

/-- The heap a run starts from and keeps: from `lo` on, below `2 ^ 64`, and
at or above the end of the cells `c` guards, so that memory allocated from
it is outside them. -/
structure Heap (c : Ir.Context) (lo : Nat) (m : Ir.Machine) : Prop where
  low : lo ≤ m.heap
  high : m.heap < 2 ^ 64
  guarded : ∀ cells, c.cells = some cells → cells.hi ≤ m.heap

/-- The end of the cells a context guards, zero when it guards none. -/
def cellsTop (c : Ir.Context) : Nat :=
  match c.cells with
  | some cells => cells.hi
  | none => 0

/-- A heap from `lo` on is one from past the cells too. -/
theorem Heap.top {c : Ir.Context} {lo : Nat} {m : Ir.Machine} (heap : Heap c lo m) :
    Heap c (max lo (cellsTop c)) m := by
  refine ⟨?_, heap.high, heap.guarded⟩
  unfold cellsTop
  split
  · next cells found => exact Nat.max_le.mpr ⟨heap.low, heap.guarded cells found⟩
  · exact Nat.max_le.mpr ⟨heap.low, Nat.zero_le _⟩

theorem cells_le_top {c : Ir.Context} {lo P : Nat} (le : max lo (cellsTop c) ≤ P) :
    ∀ cells, c.cells = some cells → cells.hi ≤ P := fun cells found => by
  have : cellsTop c = cells.hi := by unfold cellsTop; rw [found]
  omega

/-- Every value represented on the old machine has the same leaves on
the new one. This allows both scratch writes and fresh allocations. -/
def Retains (lo : Nat) (m m' : Ir.Machine) : Prop :=
  ∀ τ v ws, Leaves m.memory lo m.heap τ v ws → Leaves m'.memory lo m'.heap τ v ws

theorem Retains.refl {lo : Nat} {m : Ir.Machine} : Retains lo m m := fun _ _ _ h => h

theorem Retains.trans {lo : Nat} {a b c : Ir.Machine}
    (ab : Retains lo a b) (bc : Retains lo b c) : Retains lo a c :=
  fun τ v ws h => bc τ v ws (ab τ v ws h)

theorem Retains.env {lo : Nat} {m m' : Ir.Machine} {c : Ir.Context}
    {Γ : Pairs Ty.denote Words} {ρ : Ir.Vars}
    (keep : Retains lo m m') (env : Env c Γ ρ m lo) : Env c Γ ρ m' lo :=
  fun p mem => keep _ _ _ (env p mem)

/-- The slots of a layout's roots, as `Compile.slots` gives them. -/
def layoutSlots (l : Layout) : List ((Region × String) × Nat) :=
  l.placed.map fun p => ((p.decl.region, p.decl.name), p.base)

namespace Setting

/-- The setting of a call: code that goes on returns the bytes the source
returns, from a machine that represents the source's state (`Agrees`). -/
abbrev call (S : Setting) : Setting :=
  { S with
    β := ByteArray
    ok := fun o out st => match o with
      | .returned data m => data = out ∧ World S.l S.used S.models st m
      | _ => False }

variable (S : Setting)

/-- The lower bound of memory reachable from a live value. Scratch
ends at `lo`. In a guarded run, the emitter's cells follow scratch. -/
def floor : Nat := max S.lo (cellsTop S.c)

theorem scratch_le_floor : S.lo ≤ S.floor := Nat.le_max_left _ _

theorem cells_le_floor (cells : Ir.Cells) (found : S.c.cells = some cells) :
    cells.hi ≤ S.floor :=
  cells_le_top (Nat.le_refl _) cells found

/-- What lowering keeps through expressions and statements: the scratch words that hashing
a key uses, the slots of the layout, and join points fresh to `S.scope`. -/
structure Ready (g : Lowering) : Prop where
  scratch : 0x40 ≤ g.scratch
  slots : g.slots = layoutSlots S.l
  joins : S.joins ≤ g.nextJoin

/-- A join or loop target captured here can be invoked on any later
machine that still represents the values live here. -/
def Active (J : Ir.Join → Ir.Target) (N : Ir.Target) (m : Ir.Machine) : Prop :=
  ∀ m', Retains S.floor m m' → S.scope J N m'

theorem Active.later {S : Setting} {J : Ir.Join → Ir.Target} {N : Ir.Target}
    {m m' : Ir.Machine} (active : S.Active J N m) (keep : Retains S.floor m m') :
    S.Active J N m' :=
  fun m'' kept => active m'' (keep.trans kept)

/-- Code that ends as `R` says of a state it starts from where `P` holds:
`P` is what the source's run needs of the state, such as the hashes on the
way to the places it reaches (`Stmt.Covered`), from a scope whose join
points and loop do as `S.scope` says. -/
def Runs (Γ : Pairs Ty.denote Words) (scratch : Nat) (code : Ir.Code) (P : State → Prop)
    (R : State → Except Failure (S.β × State)) : Prop :=
  scratch ≤ S.lo → ∀ s st m, Env S.c Γ s.vars m S.floor → Heap S.c S.lo m →
    World S.l S.used S.models st m → P st → S.Active s.joins s.next m →
    Final S.ok (code.run S.c s m) (R st)

/-- `Runs` from machines where `M` holds as well, such as one whose memory
holds data copied there. -/
def RunsOn (M : Ir.Machine → Prop) (Γ : Pairs Ty.denote Words) (scratch : Nat) (code : Ir.Code)
    (P : State → Prop) (R : State → Except Failure (S.β × State)) : Prop :=
  scratch ≤ S.lo → ∀ s st m, Env S.c Γ s.vars m S.floor → Heap S.c S.lo m →
    World S.l S.used S.models st m → P st → S.Active s.joins s.next m → M m →
      Final S.ok (code.run S.c s m) (R st)

/-- A continuation that goes on as `K` does with the value it is given,
from a state where `P` holds of the value. -/
def UseOk (Γ : Pairs Ty.denote Words) (g : Lowering) {τ : Ty} (use : Use)
    (P : τ.denote → State → Prop) (K : τ.denote → State → Except Failure (S.β × State)) :
    Prop :=
  ∀ ws g₁, g.Le g₁ → Reads g₁.nextVar ws → Sat (use ws) g₁ fun code g₂ =>
    ∀ v, S.Runs (⟨τ, v, ws⟩ :: Γ) g₂.scratch code (P v) (K v)

/-- The code of an expression computes it and goes on with its value. -/
def ExprOk (Γ : Pairs Ty.denote Words) {τ : Ty} (e₁ : Expr Ty.denote τ) (e₂ : Expr Words τ) :
    Prop :=
  ∀ (g : Lowering) (use : Use) (P : τ.denote → State → Prop)
    (K : τ.denote → State → Except Failure (S.β × State)) tail,
    S.Ready g → Below Γ g.nextVar → S.UseOk Γ g use P K →
      Sat (expr e₂ use tail) g fun code g' =>
        S.Runs Γ g'.scratch code (fun st => ∀ v, e₁.eval S.ctx = .ok v → P v st)
          fun st => (e₁.eval S.ctx).bind (K · st)

end Setting

/-! ### Variables -/

theorem Reads.mono {n n' : Nat} {ws : List Ir.Expr} (reads : Reads n ws) (le : n ≤ n') :
    Reads n' ws := fun w mem v free => Nat.lt_of_lt_of_le (reads w mem v free) le

theorem Below.mono {Γ : Pairs Ty.denote Words} {n n' : Nat} (below : Below Γ n) (le : n ≤ n') :
    Below Γ n' := fun p mem => (below p mem).mono le

theorem Below.cons {Γ : Pairs Ty.denote Words} {n : Nat} {τ : Ty} {v : τ.denote}
    {ws : List Ir.Expr} (reads : Reads n ws) (below : Below Γ n) : Below (⟨τ, v, ws⟩ :: Γ) n := by
  intro p mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact reads
  · exact below p mem

theorem Reads.append {n : Nat} {xs ys : List Ir.Expr} (rx : Reads n xs) (ry : Reads n ys) :
    Reads n (xs ++ ys) := by
  intro w mem
  rcases List.mem_append.mp mem with mem | mem
  · exact rx w mem
  · exact ry w mem

theorem Reads.lit (n : Nat) (w : U256) : Reads n [.lit w] := by
  intro e mem v free
  simp only [List.mem_singleton] at mem
  subst mem
  simp [Ir.Expr.free] at free

theorem Reads.var {n v : Nat} (lt : v < n) : Reads n [.var v] := by
  intro e mem u free
  simp only [List.mem_singleton] at mem
  subst mem
  simp only [Ir.Expr.free, List.mem_singleton] at free
  exact free ▸ lt

/-- Words read the same after a variable at or past their bound is set. -/
theorem Reads.eval_set {n : Nat} {ws : List Ir.Expr} (reads : Reads n ws) (c : Ir.Context)
    (ρ : Ir.Vars) {v : Nat} (le : n ≤ v) (w : U256) :
    ws.map (·.eval c (ρ.set v w)) = ws.map (·.eval c ρ) := by
  apply List.map_congr_left
  intro e mem
  apply Ir.Expr.eval_congr
  intro u free
  have lt : u < n := reads e mem u free
  have ne : u ≠ v := Nat.ne_of_lt (Nat.lt_of_lt_of_le lt le)
  simp only [Ir.Vars.set, ne, ↓reduceIte]

theorem Env.mono {c : Ir.Context} {Γ Γ' : Pairs Ty.denote Words} {ρ : Ir.Vars} {m : Ir.Machine}
    {lo : Nat} (env : Env c Γ' ρ m lo) (sub : ∀ p ∈ Γ, p ∈ Γ') : Env c Γ ρ m lo :=
  fun p mem => env p (sub p mem)

theorem Env.tail {c : Ir.Context} {Γ : Pairs Ty.denote Words} {ρ : Ir.Vars} {m : Ir.Machine}
    {lo : Nat} {p : (τ : Ty) × τ.denote × Words τ} (env : Env c (p :: Γ) ρ m lo) :
    Env c Γ ρ m lo :=
  env.mono fun _ mem => List.mem_cons_of_mem _ mem

theorem Env.cons {c : Ir.Context} {Γ : Pairs Ty.denote Words} {ρ : Ir.Vars} {m : Ir.Machine}
    {lo : Nat} {τ : Ty} {v : τ.denote} {ws : List Ir.Expr} (rep : Rep c ρ m lo τ v ws)
    (env : Env c Γ ρ m lo) : Env c (⟨τ, v, ws⟩ :: Γ) ρ m lo := by
  intro p mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact rep
  · exact env p mem

/-- Source variables keep their values when a fresh variable is set. -/
theorem Env.set {c : Ir.Context} {Γ : Pairs Ty.denote Words} {ρ : Ir.Vars} {m : Ir.Machine}
    {lo n : Nat} (env : Env c Γ ρ m lo) (below : Below Γ n) {v : Nat} (le : n ≤ v) (w : U256) :
    Env c Γ (ρ.set v w) m lo := by
  intro p mem
  have rep := env p mem
  unfold Rep at rep ⊢
  rw [(below p mem).eval_set c ρ le w]
  exact rep

/-! ### Runs and continuations -/

namespace Setting

variable {S : Setting}

theorem Ready.mono {g g' : Lowering} (ready : S.Ready g) (le : g.Le g') : S.Ready g' :=
  ⟨Nat.le_trans ready.scratch le.scratch, le.slots.trans ready.slots,
    Nat.le_trans ready.joins le.joins⟩

theorem Runs.mono_scratch {Γ : Pairs Ty.denote Words} {n n' : Nat} {code : Ir.Code}
    {P : State → Prop} {R : State → Except Failure (S.β × State)} (runs : S.Runs Γ n code P R)
    (le : n ≤ n') : S.Runs Γ n' code P R := by
  intro bound s st m env heap world
  exact runs (by omega) s st m env heap world

/-- `Runs` asks nothing of the machine. -/
theorem Runs.on {Γ : Pairs Ty.denote Words} {n : Nat} {code : Ir.Code} {P : State → Prop}
    {R : State → Except Failure (S.β × State)} (runs : S.Runs Γ n code P R)
    (M : Ir.Machine → Prop) : S.RunsOn M Γ n code P R :=
  fun bound s st m env heap world hold scope _ => runs bound s st m env heap world hold scope

/-- Code for more source variables is code for fewer, when the words of the
others are known. -/
theorem Runs.weaken {Γ Γ' : Pairs Ty.denote Words} {n : Nat} {code : Ir.Code}
    {P : State → Prop} {R : State → Except Failure (S.β × State)} (runs : S.Runs Γ' n code P R)
    (known : ∀ ρ m, Env S.c Γ ρ m S.floor → Env S.c Γ' ρ m S.floor) : S.Runs Γ n code P R := by
  intro le s st m env heap world
  exact runs le s st m (known _ _ env) heap world

/-- Code that ends as `R` says ends as `R'` does from states where `P'`
holds, when `P'` asks more and `R'` is `R` there. -/
theorem Runs.conv {Γ : Pairs Ty.denote Words} {n : Nat} {code : Ir.Code}
    {P P' : State → Prop} {R R' : State → Except Failure (S.β × State)}
    (runs : S.Runs Γ n code P R) (pre : ∀ st, P' st → P st)
    (same : ∀ st, P' st → R st = R' st) : S.Runs Γ n code P' R' := by
  intro le s st m env heap world hold
  rw [← same st hold]
  exact runs le s st m env heap world (pre st hold)

/-- `Runs.conv` of `RunsOn`. -/
theorem RunsOn.conv {M : Ir.Machine → Prop} {Γ : Pairs Ty.denote Words} {n : Nat}
    {code : Ir.Code} {P P' : State → Prop} {R R' : State → Except Failure (S.β × State)}
    (runs : S.RunsOn M Γ n code P R) (pre : ∀ st, P' st → P st)
    (same : ∀ st, P' st → R st = R' st) : S.RunsOn M Γ n code P' R' := by
  intro le s st m env heap world hold
  rw [← same st hold]
  exact runs le s st m env heap world (pre st hold)

theorem UseOk.mono {Γ : Pairs Ty.denote Words} {g g' : Lowering} {τ : Ty} {use : Use}
    {P : τ.denote → State → Prop} {K : τ.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) (le : g.Le g') : S.UseOk Γ g' use P K :=
  fun ws g₁ le₁ reads => ok ws g₁ (le.trans le₁) reads

/-- A continuation for fewer source variables is one for more. -/
theorem UseOk.weaken {Γ Γ' : Pairs Ty.denote Words} {g : Lowering} {τ : Ty} {use : Use}
    {P : τ.denote → State → Prop} {K : τ.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) (sub : ∀ p ∈ Γ, p ∈ Γ') : S.UseOk Γ' g use P K := by
  intro ws g₁ le reads
  refine (ok ws g₁ le reads).mono fun code g₂ runs v => ?_
  refine (runs v).weaken fun ρ m env => ?_
  intro p mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact env _ List.mem_cons_self
  · exact env p (List.mem_cons_of_mem _ (sub p mem))

/-- Uses a value at once: the continuation, given words of the value. -/
theorem UseOk.apply {Γ : Pairs Ty.denote Words} {g : Lowering} {τ : Ty} {use : Use}
    {P : τ.denote → State → Prop} {K : τ.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) {ws : List Ir.Expr} (reads : Reads g.nextVar ws) {v : τ.denote}
    (known : ∀ ρ m, Env S.c Γ ρ m S.floor → Rep S.c ρ m S.floor τ v ws) :
    Sat (use ws) g fun code g' => S.Runs Γ g'.scratch code (P v) (K v) :=
  (ok ws g (.refl g) reads).mono fun _ _ runs =>
    (runs v).weaken fun ρ m env => env.cons (known ρ m env)

end Setting

/-! ### Naming -/

/-- What holds of a step's result for each of some values holds for all. -/
theorem Sat.forall {α ι : Type} {x : LowerM α} {g : Lowering} {Q : ι → α → Lowering → Prop}
    (i₀ : ι) (each : ∀ i, Sat x g (Q i)) : Sat x g fun a g' => ∀ i, Q i a g' :=
  fun a g' run => ⟨(each i₀ a g' run).1, fun i => (each i a g' run).2⟩

theorem Sat.and {α : Type} {x : LowerM α} {g : Lowering} {P Q : α → Lowering → Prop}
    (p : Sat x g P) (q : Sat x g Q) : Sat x g fun a g' => P a g' ∧ Q a g' :=
  fun a g' run => ⟨(p a g' run).1, (p a g' run).2, (q a g' run).2⟩

namespace Setting

variable {S : Setting}

/-- Names an expression among the words of a source variable: the code
that uses the name goes on for a source variable whose words have the
name in its place. -/
theorem named_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {σ : Ty} {v : σ.denote}
    {pre post : List Ir.Expr} {e : Ir.Expr} (mem : ⟨σ, v, pre ++ e :: post⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {use : Ir.Expr → LowerM Ir.Code} {P : State → Prop}
    {R : State → Except Failure (S.β × State)}
    (cont : ∀ e' g₁, g.Le g₁ → Below (⟨σ, v, pre ++ e' :: post⟩ :: Γ) g₁.nextVar →
      Sat (use e') g₁ fun code g₂ =>
        S.Runs (⟨σ, v, pre ++ e' :: post⟩ :: Γ) g₂.scratch code P R) :
    Sat (named e use) g fun code g' => S.Runs Γ g'.scratch code P R := by
  unfold named
  split
  · refine (cont e g (.refl g) (Below.cons (below _ mem) below)).mono fun code g' runs => ?_
    exact runs.weaken fun ρ m env => env.cons (env _ mem)
  · refine Sat.bind (Sat.freshVar' ?_)
    have le : g.Le { g with nextVar := g.nextVar + 1 } :=
      ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩
    have reads := below _ mem
    have readsNew : Reads (g.nextVar + 1) (pre ++ .var g.nextVar :: post) := by
      intro w inn
      rcases List.mem_append.mp inn with inPre | inPost
      · exact (reads.mono (Nat.le_succ _)) w (List.mem_append_left _ inPre)
      · rcases List.mem_cons.mp inPost with rfl | inPost
        · exact Reads.var (Nat.lt_succ_self _) _ List.mem_cons_self
        · exact (reads.mono (Nat.le_succ _)) w
            (List.mem_append_right _ (List.mem_cons_of_mem _ inPost))
    refine Sat.bind ((cont (.var g.nextVar) _ le
      (Below.cons readsNew (below.mono (Nat.le_succ _)))).mono fun code g₂ runs => ?_)
    refine Sat.pure' fun bound s st m env heap world hold scope => ?_
    simp only [Ir.Code.run]
    refine runs bound _ st m ?_ heap world hold scope
    refine Env.cons ?_ (env.set below (Nat.le_refl _) _)
    have known := env _ mem
    unfold Rep at known ⊢
    have prePart : pre.map (·.eval S.c (s.vars.set g.nextVar (e.eval S.c s.vars)))
        = pre.map (·.eval S.c s.vars) :=
      Reads.eval_set (n := g.nextVar) (fun w inn => reads w (List.mem_append_left _ inn)) _ _
        (Nat.le_refl _) _
    have postPart : post.map (·.eval S.c (s.vars.set g.nextVar (e.eval S.c s.vars)))
        = post.map (·.eval S.c s.vars) :=
      Reads.eval_set (n := g.nextVar)
        (fun w inn => reads w (List.mem_append_right _ (List.mem_cons_of_mem _ inn))) _ _
        (Nat.le_refl _) _
    simp only [List.map_append, List.map_cons] at known ⊢
    rw [prePart, postPart]
    simpa [Ir.Expr.eval, Ir.Vars.set] using known

end Setting

end Omegyu.Compile.Sim
