import Omegyu.Compile.Law.Codec.Load
import Omegyu.Compile.Law.Lower.Place

/-!
# Allocating aligned memory

The decoder and DSL expressions share the same heap. An allocation either
leaves old data intact and advances the heap or panics with code 0x41.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- A machine grown keeps the source state it holds. -/
theorem World.grow {l : Layout} {used : Slot.Footprint} {st : State} {m m' : Ir.Machine}
    {owner : Address} {R : Models owner}
    (world : Sim.World l used R st m) (grown : Grown m m') : Sim.World l used R st m' :=
  world.machine (by rw [grown.rest]) (by rw [grown.rest]) (by rw [grown.rest])
    (by rw [grown.rest]) (by rw [grown.rest])

/-- Allocating `n` bytes, a whole number of words: the code panics with
`Panic(0x41)` unless they end below `2 ^ 64`, and otherwise goes on with
their address, the old heap, past which the heap now is, memory unchanged. -/
theorem allocate_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop}
    (size : Ir.Expr) (n lo : Nat) (k : Ir.Expr → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop) (stable : Stable g.nextVar pre)
    (reads : Sim.Reads g.nextVar [size])
    (eval : ∀ s m, pre s m → size.eval c s.vars = BitVec.ofNat 256 n ∧ n % 32 = 0 ∧
      n < 2 ^ 192 ∧ Heap c lo m)
    (oom : ∀ s m, pre s m → 2 ^ 64 ≤ m.heap + n →
      ∀ g', post g' (.limited (.allocation m.heap n)))
    (cont : ∀ p g₁, g.Le g₁ → Sim.Reads g₁.nextVar [p] → Sat (k p) g₁ fun code g₂ =>
      Does c code (fun s m => ∃ m₀, pre s m₀ ∧ Heap c lo m₀ ∧ Grown m₀ m ∧
        m.memory = m₀.memory ∧ p.eval c s.vars = BitVec.ofNat 256 m₀.heap ∧
        m.heap = m₀.heap + n) (post g₂)) :
    Sat (allocate size k) g fun code g' => Does c code pre (post g') := by
  unfold allocate
  refine named_does stable reads fun size' g₁ le₁ reads' => ?_
  have le : g.Le { g₁ with nextVar := g₁.nextVar + 1 } :=
    le₁.trans ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  refine Sat.bind (Sat.freshVar' (Sat.bind
    ((cont (.var g₁.nextVar) _ le (Reads.var (Nat.lt_succ_self _))).mono
      fun y g₂ does => Sat.pure' ?_)))
  intro s m ⟨h, same⟩
  obtain ⟨hn, whole, nlt, heap⟩ := eval s m h
  have high := heap.high
  have far : g.nextVar ≤ g₁.nextVar := le₁.vars
  have setEval {e : Ir.Expr} {n' : Nat} (reads : Sim.Reads n' [e]) (le : n' ≤ g₁.nextVar) :
      e.eval c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap)) = e.eval c s.vars :=
    (Stable.eval (c := c) reads (e.eval c s.vars)) s m g₁.nextVar _ le rfl
  have pEval : (Ir.Expr.var g₁.nextVar).eval c
      (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap)) = BitVec.ofNat 256 m.heap := by
    simp only [Ir.Expr.eval, Ir.Vars.set, ↓reduceIte]
  have nNat : (size'.eval c s.vars).toNat = n := by
    rw [same, hn, toNat_lit (by omega)]
  have round : (n + 31) / 32 * 32 = n := by omega
  have check := overruns_eval c _ (.var g₁.nextVar) size' m.heap n pEval
    (by rw [setEval reads' (Nat.le_refl _), same, hn]) (by omega)
  simp only [Ir.Code.run, nNat, round]
  by_cases fits : m.heap + n < 2 ^ 64
  · simp only [check.mpr fits, ne_eq, not_true_eq_false, ↓reduceIte]
    exact does _ _ ⟨m, stable s m _ _ far h, heap, ⟨Nat.le_add_right _ _, fits,
      fun _ _ => rfl, rfl⟩, rfl, pEval, rfl⟩
  · simp only [ne_eq, mt check.mp fits, not_false_eq_true, ↓reduceIte]
    rw [pEval, setEval reads' (Nat.le_refl _), Ir.Bound.demand, nNat, toNat_lit (by omega)]
    exact oom s m h (by omega) g₂

end Omegyu.Compile.Codec
