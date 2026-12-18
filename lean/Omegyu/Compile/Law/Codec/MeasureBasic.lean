import Omegyu.Compile.Lower.Measure
import Omegyu.Compile.Law.Codec.SerialSize

/-!
# Checking a byte cursor

Each step preserves its input machine, or ends in memory panic when
the new address exceeds the heap limit. Counts in the laws are words.
The cursor on the machine always counts bytes.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

def Measured (c : Ir.Context) (pre : Ir.Scope → Ir.Machine → Prop)
    (end_ : Nat) (stop : Ir.Expr) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  pre s m ∧ end_ < 2 ^ 64 ∧ stop.eval c s.vars = BitVec.ofNat 256 end_

def AllowsLimits (post : Lowering → Ir.Outcome → Prop) : Prop :=
  ∀ g, Sim.AllowsLimit (post g)

def Measures (f : Measure) (held : Representation) (N : Nat) : Prop :=
  ∀ ⦃c : Ir.Context⦄ ⦃post : Lowering → Ir.Outcome → Prop⦄ (ws : List Ir.Expr) (at_ : Ir.Expr)
    (ls : List U256) (B lo : Nat) (use : Ir.Expr → LowerM Ir.Code)
    (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop),
    AllowsLimits post → Stable g.nextVar pre → Sim.Reads g.nextVar ws → Sim.Reads g.nextVar [at_] →
    (∀ s m, pre s m → at_.eval c s.vars = BitVec.ofNat 256 B ∧ B < 2 ^ 64 ∧
      ws.map (·.eval c s.vars) = ls ∧ held m.memory lo m.heap ls ∧
      (∀ cell, c.cells = some cell → cell.hi ≤ lo)) →
    (∀ stop g₁, g.Le g₁ → Sim.Reads g₁.nextVar [stop] →
      Sat (use stop) g₁ fun k g₂ => Does c k (Measured c pre (B + 32 * N) stop) (post g₂)) →
    Sat (f ws at_ use) g fun code g' => Does c code pre (post g')

variable {c : Ir.Context} {pre : Ir.Scope → Ir.Machine → Prop}
  {post : Lowering → Ir.Outcome → Prop} {at_ bytes : Ir.Expr} {g : Lowering}
  {B N : Nat} {use : Ir.Expr → LowerM Ir.Code}

theorem Measured.stable (stable : Stable g.nextVar pre) (reads : Sim.Reads g.nextVar [at_]) :
    Stable g.nextVar (Measured c pre B at_) :=
  fun s m v w le h => ⟨stable s m v w le h.1, h.2.1, Stable.eval reads _ s m v w le h.2.2⟩

theorem advance_does (oom : AllowsLimits post) (stable : Stable g.nextVar pre)
    (dest : Sim.Reads g.nextVar [at_]) (amount : Sim.Reads g.nextVar [bytes])
    (eval : ∀ s m, pre s m → at_.eval c s.vars = BitVec.ofNat 256 B ∧
      bytes.eval c s.vars = BitVec.ofNat 256 (32 * N) ∧ B + 32 * N < 2 ^ 256)
    (cont : ∀ stop g₁, g.Le g₁ → Sim.Reads g₁.nextVar [stop] →
      Sat (use stop) g₁ fun k g₂ => Does c k (Measured c pre (B + 32 * N) stop) (post g₂)) :
    Sat (advance bytes at_ use) g fun code g' => Does c code pre (post g') := by
  unfold advance
  let ready (s : Ir.Scope) (m : Ir.Machine) := pre s m ∧ B + 32 * N < 2 ^ 64
  refine Sat.bind ((named_does (c := c) (post := post) (pre := ready)
    (stable.and (Stable.const _)) (Reads.sum dest amount)
    (fun stop g₁ le reads => (cont stop g₁ le reads).mono fun _ _ d => d.weaken ?_)).mono
    fun _ g₂ d => Sat.pure' ?_)
  · intro s m hp
    obtain ⟨pos, size, small⟩ := eval s m hp
    have check := overruns_eval _ _ _ _ _ _ pos size small
    simp only [Ir.Code.run]
    split
    · next over =>
      have exceeds : 2 ^ 64 ≤ B + 32 * N := Nat.le_of_not_gt (fun h => over (check.mpr h))
      rw [pos, size, Ir.Bound.demand, toNat_lit (by omega), toNat_lit (by omega)]
      exact oom _ (.encoding B (32 * N)) exceeds
    · next h => exact d s m ⟨hp, check.mp (Decidable.of_not_not h)⟩
  · rintro s m ⟨⟨hp, fits⟩, h⟩
    obtain ⟨pos, size, _⟩ := eval s m hp
    exact ⟨hp, fits, by rw [h, eval_sum, pos, size, ← BitVec.ofNat_add]⟩

theorem advanceWords_does (N : Nat) (oom : AllowsLimits post) (stable : Stable g.nextVar pre)
    (dest : Sim.Reads g.nextVar [at_])
    (eval : ∀ s m, pre s m → at_.eval c s.vars = BitVec.ofNat 256 B ∧ B < 2 ^ 64)
    (cont : ∀ stop g₁, g.Le g₁ → Sim.Reads g₁.nextVar [stop] →
      Sat (use stop) g₁ fun k g₂ => Does c k (Measured c pre (B + 32 * N) stop) (post g₂)) :
    Sat (advanceWords N at_ use) g fun code g' => Does c code pre (post g') := by
  unfold advanceWords
  split
  · subst N
    refine (cont at_ g (.refl _) dest).mono fun _ _ d => d.weaken ?_
    intro s m hp
    simpa only [Nat.mul_zero, Nat.add_zero] using
      (show Measured c pre B at_ s m from ⟨hp, (eval s m hp).2, (eval s m hp).1⟩)
  split
  · next small =>
    unfold heapLimit at small
    refine advance_does oom stable dest (Reads.lit _) ?_ cont
    intro s m hp
    obtain ⟨pos, high⟩ := eval s m hp
    exact ⟨pos, rfl, by omega⟩
  · next over =>
    exact Sat.pure' fun _ _ _ => oom _ (.minimum (32 * N)) (Nat.lt_of_not_ge over)

theorem Measures.fixed (held : Representation) (N : Nat) :
    Measures (fun _ => advanceWords N) held N := by
  intro c post ws at_ ls B lo use g pre oom stable _ dest eval cont
  exact advanceWords_does _ oom stable dest (fun s m hp =>
    ⟨(eval s m hp).1, (eval s m hp).2.1⟩) cont

variable {f h : Measure} {p q : Representation} {M : Nat}

theorem Measures.adjust (law : Measures f p N)
    (imply : ∀ mem lo heap ls, q mem lo heap ls → p mem lo heap ls ∧ M = N) :
    Measures f q M := by
  intro c post ws at_ ls B lo use g pre oom stable reads dest eval cont
  refine law ws at_ ls B lo use g pre oom stable reads dest ?_ fun stop g₁ le r =>
    (cont stop g₁ le r).mono fun _ _ d => d.weaken ?_
  · intro s m hp
    obtain ⟨pos, high, words, valid, clear⟩ := eval s m hp
    exact ⟨pos, high, words, (imply _ _ _ _ valid).1, clear⟩
  · intro s m done
    rw [(imply _ _ _ _ (eval s m done.1).2.2.2.1).2]
    exact done

theorem Measures.seq (n : Nat) (first : Measures f p N) (rest : Measures h q M) :
    Measures (fun ws at_ use => f (ws.take n) at_ fun next => h (ws.drop n) next use)
      (fun mem lo heap ls => p mem lo heap (ls.take n) ∧ q mem lo heap (ls.drop n)) (N + M) := by
  intro c post ws at_ ls B lo use g pre oom stable reads dest eval cont
  refine first _ at_ (ls.take n) B lo _ g pre oom stable (Reads.take reads n) dest ?_ ?_
  · intro s m hp
    obtain ⟨pos, high, words, ⟨held, _⟩, clear⟩ := eval s m hp
    exact ⟨pos, high, by rw [List.map_take, words], held, clear⟩
  · intro t g₁ le rt
    refine rest _ t (ls.drop n) (B + 32 * N) lo _ g₁ _ oom
      (Measured.stable (stable.mono le.vars) rt) ((Reads.drop reads n).mono le.vars) rt ?_
      fun stop g₂ le₂ r => (cont stop g₂ (le.trans le₂) r).mono fun _ _ d => d.weaken ?_
    · rintro s m ⟨hp, high, pos⟩
      obtain ⟨_, _, words, ⟨_, held⟩, clear⟩ := eval s m hp
      exact ⟨pos, high, by rw [List.map_drop, words], held, clear⟩
    · rintro s m ⟨⟨hp, _⟩, high, pos⟩
      rw [Nat.mul_add, ← Nat.add_assoc]
      exact ⟨hp, high, pos⟩

end Omegyu.Compile.Codec
