import Omegyu.Compile.Law.Codec.Lay
import Omegyu.Compile.Law.Codec.Resident
import Omegyu.Compile.Law.Codec.String

/-!
# What reading a component from the payload must do

`ComponentLaw τ`: the code `component d.source τ` makes, for a component of
a tuple at `b` whose head is at `b + h` and whose tail must start at
`b + t`, reverts without data unless the payload holds a value there as
`Lay` says, may run out of memory (`Panic(0x41)`), and otherwise goes on
with the value's leaves, in the input buffer or fresh memory from `fence` up to the heap, and
where the tails then end, within the data.  `MembersLaw τs`: the same of
`members` for the components of a tuple.  `lay_unique`: the data holds one
value at most at a place.

The cases are proved apart, each from the laws of the types it holds:
`componentLaw` assembles them by recursion on the type.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

abbrev Payload.Lays {c : Ir.Context} (d : Payload c) :=
  Lay d.word d.stop d.limit

abbrev Payload.LaysAll {c : Ir.Context} (d : Payload c) :=
  LayAll d.word d.stop d.limit

/-- The leaves of a value in memory survive the machine growing. -/
theorem Rep.grow {c : Ir.Context} {ρ : Ir.Vars} {m m' : Ir.Machine} {lo : Nat} {τ : Ty}
    {x : τ.denote} {ws : List Ir.Expr} (rep : Rep c ρ m lo τ x ws) (grown : Grown m m') :
    Rep c ρ m' lo τ x ws :=
  Leaves.grow (fun i _ lt => grown.agree i lt) grown.le grown.high τ x _ rep

/-- The law of the code reading a component of type `τ` from the payload. -/
def ComponentLaw (τ : Ty) : Prop :=
  ∀ {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} (d : Payload c) (base head tail : Ir.Expr)
    (b h t fence : Nat) (buf : Buffer) (use : List Ir.Expr → Ir.Expr → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop),
    d.vars ≤ g.nextVar → τ.small = true → Stable g.nextVar pre → GrowStable pre →
    Sim.Reads g.nextVar [base] → Sim.Reads g.nextVar [head] → Sim.Reads g.nextVar [tail] →
    (∀ s m, pre s m → d.stop < 2 ^ 64 ∧ d.Ready buf b s m ∧
      base.eval c s.vars = BitVec.ofNat 256 b ∧ head.eval c s.vars = BitVec.ofNat 256 (b + h) ∧
      tail.eval c s.vars = BitVec.ofNat 256 t ∧ b + h + 32 * τ.headSize ≤ d.stop ∧
      b + t ≤ d.stop ∧ Heap c fence m ∧ buf.Safe c fence) →
    ((∃ s m, pre s m) → (¬ ∃ x, Payload.Lays d b τ x h t) → ∀ g', post g' (.reverted .empty)) →
    (∀ g', Sim.AllowsLimit (post g')) →
    (∀ ws t' g₁, g.Le g₁ → Sim.Reads g₁.nextVar ws → Sim.Reads g₁.nextVar [t'] →
      Sat (use ws t') g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
        ∃ x, Payload.Lays d b τ x h t ∧ Decoded buf c s.vars m fence τ x ws ∧
          b + t + 32 * tailWords τ x ≤ d.stop ∧
          t'.eval c s.vars = BitVec.ofNat 256 (t + 32 * tailWords τ x)) (post g₂)) →
    Sat (component d.source τ base head tail use) g fun code g' => Does c code pre (post g')

/-- The law of the code reading the components of a tuple at `b` from the
payload, their heads from `b + h`. -/
def MembersLaw (τs : List Ty) : Prop :=
  ∀ {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} (d : Payload c) (base tail : Ir.Expr)
    (b h t fence : Nat) (buf : Buffer) (use : List Ir.Expr → Ir.Expr → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop),
    d.vars ≤ g.nextVar → Values.small τs = true → Stable g.nextVar pre → GrowStable pre →
    Sim.Reads g.nextVar [base] → Sim.Reads g.nextVar [tail] →
    (∀ s m, pre s m → d.stop < 2 ^ 64 ∧ d.Ready buf b s m ∧
      base.eval c s.vars = BitVec.ofNat 256 b ∧ tail.eval c s.vars = BitVec.ofNat 256 t ∧
      b + h + 32 * Values.headSize τs ≤ d.stop ∧ b + t ≤ d.stop ∧
      Heap c fence m ∧ buf.Safe c fence) →
    ((∃ s m, pre s m) → (¬ ∃ xs, Payload.LaysAll d b τs xs h t) → ∀ g', post g' (.reverted .empty)) →
    (∀ g', Sim.AllowsLimit (post g')) →
    (∀ ws t' g₁, g.Le g₁ → Sim.Reads g₁.nextVar ws → Sim.Reads g₁.nextVar [t'] →
      Sat (use ws t') g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
        ∃ xs, Payload.LaysAll d b τs xs h t ∧
          ResidentAll buf fence m.memory m.heap τs xs (ws.map (·.eval c s.vars)) ∧
          b + t + 32 * tailsAll τs xs ≤ d.stop ∧
          t'.eval c s.vars = BitVec.ofNat 256 (t + 32 * tailsAll τs xs)) (post g₂)) →
    Sat (members d.source base τs h tail use) g fun code g' => Does c code pre (post g')

end Omegyu.Compile.Codec
