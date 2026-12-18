import Omegyu.Compile.Law.Lower.Expr
import Omegyu.Compile.Law.Codec.Allocate
import Omegyu.Compile.Law.Codec.Load

/-!
# Building literal values

A builder may allocate. All earlier memory survives so the next component
can use the pointers of its predecessors. The proof tracks the actual
width of every result, including a zero-word element.
-/

namespace Omegyu.Compile.Sim

open LowerM Codec

/-- A value represented by the given leaves after building a literal. -/
def Literal (lo : Nat) (τ : Ty) (x : τ.denote) (m : Ir.Machine) (ws : List U256) : Prop :=
  Leaves m.memory lo m.heap τ x ws

def Built (c : Ir.Context) (pre : Ir.Scope → Ir.Machine → Prop)
    (F : Ir.Machine → List U256 → Prop) (ws : List Ir.Expr) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  ∃ m₀, pre s m₀ ∧ Grown m₀ m ∧ F m (ws.map (·.eval c s.vars))

/-- On a successful translation, either allocation fails or the continuation
receives the literal's leaves in a machine with fresh memory. -/
def Builds (c : Ir.Context) (lo : Nat) (build : Use → LowerM Ir.Code)
    (F : Ir.Machine → List U256 → Prop) : Prop :=
  ∀ {post : Lowering → Ir.Outcome → Prop} (use : Use) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop), Stable g.nextVar pre →
    (∀ s m, pre s m → Heap c lo m) → (∀ g', Sim.AllowsLimit (post g')) →
    (∀ ws g₁, g.Le g₁ → Sim.Reads g₁.nextVar ws →
      Sat (use ws) g₁ fun k g₂ => Does c k (Built c pre F ws) (post g₂)) →
    Sat (build use) g fun code g' => Does c code pre (post g')

namespace Builds

variable {c : Ir.Context} {lo : Nat} {first second : Use → LowerM Ir.Code}
  {F G H : Ir.Machine → List U256 → Prop}

theorem words (ws : List U256) (holds : ∀ m, F m ws) :
    Builds c lo (fun use => use (ws.map .lit)) F := by
  intro post use g pre stable heap oom cont
  refine (cont _ g (.refl _) (Sim.Reads.lits _ ws)).mono fun _ _ does => does.weaken ?_
  intro s m h
  refine ⟨m, h, .refl (heap s m h).high, ?_⟩
  simpa [Function.comp_def, Ir.Expr.eval] using holds m

theorem append (x : Builds c lo first F) (y : Builds c lo second G)
    (join : ∀ m m' xs ys, Grown m m' → F m xs → G m' ys → H m' (xs ++ ys)) :
    Builds c lo (fun use => first fun xs => second fun ys => use (xs ++ ys)) H := by
  intro post use g pre stable heap oom cont
  refine x _ g pre stable heap oom fun xs g₁ le rx => ?_
  have next : Stable g₁.nextVar (Built c pre F xs) := by
    rintro s m v w lt ⟨m₀, h, grown, holds⟩
    exact ⟨m₀, stable.mono le.vars s m₀ v w lt h, grown,
      by rw [rx.eval_set c s.vars lt w]; exact holds⟩
  refine y _ g₁ _ next (fun s _ ⟨m₀, h, grown, _⟩ => Codec.Heap.grow (heap s m₀ h) grown)
    oom fun ys g₂ more ry => ?_
  refine (cont _ _ (le.trans more) (Sim.Reads.append (rx.mono more.vars) ry)).mono
    fun _ _ does => does.weaken ?_
  rintro s m' ⟨m, ⟨m₀, h, before, left⟩, after, right⟩
  exact ⟨m₀, h, before.trans after, by rw [List.map_append]; exact join m m' _ _ after left right⟩

theorem run {S : Setting} {Γ : Pairs Ty.denote Words} {g : Lowering}
    {τ : Ty} {x : τ.denote} {k : Use} {P : State → Prop}
    {R : State → Except Failure (S.β × State)}
    (builder : Builds S.c S.floor first (Literal S.floor τ x))
    (below : Below Γ g.nextVar)
    (cont : ∀ ws g₁, g.Le g₁ → Sim.Reads g₁.nextVar ws → Sat (k ws) g₁ fun code g₂ =>
      S.Runs (⟨τ, x, ws⟩ :: Γ) g₂.scratch code P R) :
    Sat (first k) g fun code g' => S.Runs Γ g'.scratch code P R := by
  let pre (st : State) (s : Ir.Scope) (m : Ir.Machine) :=
    Env S.c Γ s.vars m S.floor ∧ Heap S.c S.lo m ∧ World S.l S.used S.models st m ∧
    P st ∧ S.Active s.joins s.next m
  let post (st : State) (g' : Lowering) (o : Ir.Outcome) :=
    g'.scratch ≤ S.lo → Final S.ok o (R st)
  have stable (st : State) : Stable g.nextVar (pre st) :=
    fun s m v w lt ⟨env, rest⟩ => ⟨env.set below lt w, rest⟩
  refine (Sat.forall (default : State) fun st => builder (post := post st) k g (pre st)
    (stable st) (fun _ _ h => Heap.top h.2.1) (fun _ _ exceeds _ => .inl exceeds) ?_).mono
    fun _ _ does bound s st m env heap world hold active =>
      does st s m ⟨env, heap, world, hold, active⟩ bound
  intro ws g₁ le reads
  refine (cont ws g₁ le reads).mono ?_
  rintro _ _ runs s m ⟨m₀, ⟨env, heap, world, hold, active⟩, grown, value⟩ bound
  exact runs bound s st m ((Codec.Env.grow env grown).cons value)
    (Codec.Heap.grow heap grown) (Codec.World.grow world grown) hold (active.later (grown.retains _))

end Builds
end Omegyu.Compile.Sim
