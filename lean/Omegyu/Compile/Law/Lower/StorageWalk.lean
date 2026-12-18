import Omegyu.Compile.Law.Lower.StoragePair

/-!
# Walking an array of dynamic elements

Each turn visits a source element, its storage address in slots, and its
memory address in bytes. The enclosing proof supplies the invariant for
the prefix already transferred. Slots use modular arithmetic. Memory
addresses stay within the array's allocation.
-/

namespace Omegyu.Compile.Sim.StorageArray

open LowerM
open Codec (Does Stable)

def address (P width i : Nat) : Nat := P + 32 + 32 * width * i

def place (base : U256) (width i : Nat) : U256 := base + BitVec.ofNat 256 (i * width)

abbrev Needs (a : Ty) := Nat → a.denote → Ir.Machine → Prop
abbrev Effect (a : Ty) := Nat → a.denote → Ir.Machine → Ir.Machine → Prop

structure Visit (S : Setting) (a : Ty) (base : U256) (P : Nat) (first p j : Ir.Expr)
    (need : Needs a) (effect : Effect a) (Q : Ir.Outcome → Prop)
    (i : Nat) (x : a.denote) (s : Ir.Scope) (m : Ir.Machine) : Prop where
  key : (sum first (times j a.size)).eval S.c s.vars = place base a.size i
  ptr : (itemAt p j a.size).eval S.c s.vars = BitVec.ofNat 256 (address P a.size i)
  clear : ∀ cl, S.c.cells = some cl → cl.hi ≤ address P a.size i
  limit : address P a.size i + 32 * a.size < 2 ^ 256
  ready : need i x m
  finish : ∀ m', effect i x m m' → Q (s.next [] m')

variable {S : Setting} {a : Ty} {base : U256} {P : Nat} {first p j n : Ir.Expr}
  {need : Needs a} {effect : Effect a} {Q : Ir.Outcome → Prop}
  {i : Nat} {x : a.denote} {g : Lowering} {xs : List a.denote}
  {pre : Ir.Scope → Ir.Machine → Prop} {post : Lowering → Ir.Outcome → Prop}

theorem Visit.stable (rf : Reads g.nextVar [first]) (rp : Reads g.nextVar [p])
    (rj : Reads g.nextVar [j]) :
    Stable g.nextVar (Visit S a base P first p j need effect Q i x) := by
  intro s m v w le h
  exact ⟨Stable.eval (Codec.Reads.sum rf (Codec.Reads.times rj _)) _ s m v w le h.key,
    Stable.eval (Codec.Reads.itemAt rp rj _) _ s m v w le h.ptr,
    h.clear, h.limit, h.ready, h.finish⟩

theorem Visit.position {s : Ir.Scope} {m : Ir.Machine}
    (h : Visit S a base P first p j need effect Q i x s m) :
    ((itemAt p j a.size).eval S.c s.vars).toNat = address P a.size i := by
  have := h.limit
  rw [h.ptr, Codec.toNat_lit (by omega)]

/-- Run a loop with no carried words, using the element law in the body.
Each turn can use fresh variables, and resumes with the original scope. -/
theorem walk (rf : Reads g.nextVar [first]) (rp : Reads g.nextVar [p])
    (inv : Nat → Ir.Machine → Ir.Machine → Prop)
    (start : ∀ s m, pre s m →
      n.eval S.c s.vars = BitVec.ofNat 256 xs.length ∧ xs.length < 2 ^ 256 ∧
      first.eval S.c s.vars = base ∧ p.eval S.c s.vars = BitVec.ofNat 256 P ∧
      S.floor ≤ P ∧ P + 32 + 32 * a.size * xs.length < 2 ^ 64 ∧ inv 0 m m)
    (advance : ∀ s m₀, pre s m₀ → ∀ i (hi : i < xs.length) m, inv i m₀ m →
      need i xs[i] m ∧ ∀ m', effect i xs[i] m m' → inv (i + 1) m₀ m')
    {turn : Ir.Expr → List Ir.Expr → Use → LowerM Ir.Code}
    (step : ∀ i x g₁, g.Le g₁ → g.nextVar < g₁.nextVar → ∀ end_,
      Sat (turn (.var g.nextVar) [] fun next => pure (.continue_ next)) g₁ fun code _ =>
        Does S.c code (Visit S a base P first p (.var g.nextVar)
          need effect (post end_) i x) (post end_))
    {rest : LowerM Ir.Code}
    (after : ∀ g₁, g.Le g₁ → Sat rest g₁ fun code g₂ =>
      Does S.c code (fun s m => ∃ m₀, pre s m₀ ∧ inv xs.length m₀ m) (post g₂)) :
    Sat (repeated n [] turn fun _ => rest) g fun code g' => Does S.c code pre (post g') := by
  let seen (i : Nat) (args : List U256) (s : Ir.Scope) (m : Ir.Machine) :=
    args = [] ∧ ∃ m₀, pre s m₀ ∧ inv i m₀ m
  refine Codec.repeated_does n [] turn _ g pre xs.length seen
    (fun _ _ _ _ h => congrArg List.length h.1) ?_ ?_ ?_
  · intro s m hp
    obtain ⟨count, bound, _, _, _, _, init⟩ := start s m hp
    exact ⟨count, bound, rfl, m, hp, init⟩
  · intro g₁ le fresh
    have lt : g.nextVar < g₁.nextVar := by simp [fresh]
    refine (Sim.Sat.forall (0, a.zero, g) fun t =>
      step t.1 t.2.1 g₁ le lt t.2.2).mono ?_
    rintro code _ run g' _ s m ⟨s₀, i, _, hi, ⟨_, m₀, hp, done⟩, _, same, idx, _, next⟩
    obtain ⟨_, few, key, ptr, low, top, _⟩ := start s₀ m₀ hp
    obtain ⟨ready, advance⟩ := advance s₀ m₀ hp i hi m done
    have addr := Nat.mul_le_mul_left (32 * a.size) hi
    rw [Nat.mul_succ] at addr
    have small : i < 2 ^ 256 := Nat.lt_trans hi few
    have offset : i * a.size < 2 ^ 256 := by
      rw [Nat.mul_comm i]
      rw [Nat.mul_assoc 32 a.size i] at addr
      omega
    have at_ : (Ir.Expr.var g.nextVar).eval S.c s.vars = BitVec.ofNat 256 i := idx
    have known {e : Ir.Expr} (read : Reads g.nextVar [e]) :
        e.eval S.c s.vars = e.eval S.c s₀.vars :=
      Ir.Expr.eval_congr S.c e fun v hv => same v (read e List.mem_cons_self _ hv)
    refine run (i, xs[i], g') s m ⟨?_, ?_, ?_, ?_, ready,
      fun m' effect => next [] m' ⟨rfl, m₀, hp, advance _ effect⟩⟩
    · rw [Codec.eval_sum, known rf, key, Codec.times_bounded_product _ _ _ _ _ at_ offset]
      rfl
    · exact Codec.itemAt_eval _ _ _ _ _ _ i ((known rp).trans ptr) at_
        (by omega) small (by omega)
    · intro cl found
      have := S.cells_le_floor cl found
      unfold address
      omega
    · simp only [address]
      omega
  · intro g₂ le _
    refine (after g₂ le).mono fun _ _ run => run.weaken ?_
    rintro s m ⟨s₀, _, rfl, rfl, hp⟩
    exact hp

end Omegyu.Compile.Sim.StorageArray
