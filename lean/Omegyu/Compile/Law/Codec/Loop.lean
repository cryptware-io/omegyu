import Omegyu.Compile.Law.Codec.Basic
import Omegyu.Compile.Law.Lower.Static

/-!
# Loops the codec makes

`repeated_does`: the law of `repeated count init turn use`, the loop of
`count` turns threading words.  An invariant `Inv i vals s₀ m` of the
turn `i`, the words `vals` of its state, the scope `s₀` the loop starts
from and the machine holds from the start (`Inv 0` of `init`), and each
turn takes it to `Inv (i + 1)`: the turn's code runs where `Turn` holds,
with the index, the state's variables and those below the loop's as said,
and a next turn that ends as `post` from `Inv (i + 1)`.  The code after
the loop runs in `s₀` with the state's variables bound to the last words,
where `Inv n` holds.
-/

namespace Omegyu.Compile.Codec

open LowerM

/-- Where the code of a turn of a loop runs: some turn `i < n` from a scope
`s₀`, `Inv i` of the state's words `vals`, with the variables below
`index` as in `s₀`, the index `i`, the state's variables `vals`, and a next
turn that ends as `Q` from `Inv (i + 1)`. -/
def Turn (index : Nat) (state : List Nat) (n : Nat)
    (Inv : Nat → List U256 → Ir.Scope → Ir.Machine → Prop) (Q : Ir.Outcome → Prop)
    (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  ∃ s₀ i vals, i < n ∧ Inv i vals s₀ m ∧ s = { s₀ with vars := s.vars, next := s.next } ∧
    (∀ v < index, s.vars v = s₀.vars v) ∧ s.vars index = BitVec.ofNat 256 i ∧
    state.map s.vars = vals ∧ ∀ vals' m', Inv (i + 1) vals' s₀ m' → Q (s.next vals' m')

/-- `Turn` survives setting a variable past the index and the state. -/
theorem Turn.stable {index k n : Nat} {state : List Nat}
    {Inv : Nat → List U256 → Ir.Scope → Ir.Machine → Prop} {Q : Ir.Outcome → Prop}
    (lt : index < k) (below : ∀ v ∈ state, v < k) : Stable k (Turn index state n Inv Q) := by
  intro s m v w le ⟨s₀, i, vals, bound, inv, shape, same, at_, vars, next⟩
  have other (u : Nat) (ltu : u < k) : s.vars.set v w u = s.vars u := by
    simp only [Ir.Vars.set, show u ≠ v by omega, ↓reduceIte]
  refine ⟨s₀, i, vals, bound, inv, ?_, fun u ltu => ?_, ?_, ?_, next⟩
  · conv => lhs; rw [shape]
  · show s.vars.set v w u = _
    rw [other u (by omega)]
    exact same u ltu
  · show s.vars.set v w index = _
    rw [other index lt]
    exact at_
  · rw [← vars]
    exact List.map_congr_left fun u mem => other u (below u mem)

/-- `n` turns of a loop from turn `i`, where `i + n` is the count. -/
theorem turns_inv {c : Ir.Context} {body after : Ir.Code} {index : Nat} {state : List Nat}
    {count : Nat} {Inv : Nat → List U256 → Ir.Scope → Ir.Machine → Prop}
    {Q : Ir.Outcome → Prop} (s₀ : Ir.Scope) (nodup : state.Nodup) (fresh : index ∉ state)
    (length : ∀ i vals s₀ m, Inv i vals s₀ m → vals.length = state.length)
    (last : ∀ vals m, Inv count vals s₀ m →
      Q (after.run c { s₀ with vars := s₀.vars.bind state vals } m))
    (step : Does c body (Turn index state count Inv Q) Q) (below : ∀ v ∈ state, index ≤ v) :
    ∀ n i, i + n = count → ∀ vals m, Inv i vals s₀ m →
      Q (Ir.turns (fun i values next m => body.run c
          { s₀ with vars := (s₀.vars.set index i).bind state values, next } m)
        (fun values m => after.run c { s₀ with vars := s₀.vars.bind state values } m) n i vals m)
  | 0, i, total, vals, m, inv => by
    simp only [Nat.add_zero] at total
    subst total
    exact last vals m inv
  | n + 1, i, total, vals, m, inv => by
    simp only [Ir.turns]
    refine step _ m ⟨s₀, i, vals, by omega, inv, ?_, fun u lt => ?_, ?_, ?_, ?_⟩
    · rfl
    · show (s₀.vars.set index _).bind state vals u = _
      rw [Inline.bind_other state vals fun mem => Nat.lt_irrefl _
        (Nat.lt_of_lt_of_le lt (below u mem))]
      simp only [Ir.Vars.set, show u ≠ index by omega, ↓reduceIte]
    · show (s₀.vars.set index _).bind state vals index = _
      rw [Inline.bind_other state vals fresh]
      simp [Ir.Vars.set]
    · exact Sim.map_bound state nodup (length i vals s₀ m inv)
    · intro vals' m' inv'
      exact turns_inv s₀ nodup fresh length last step below n (i + 1) (by omega) vals' m' inv'

/-- The law of a loop: an invariant `Inv` that holds from the start, that
each turn keeps (`Turn`), and from which the code after the loop ends as
`post` says. -/
theorem repeated_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop}
    (count : Ir.Expr) (init : List Ir.Expr) (turn : Ir.Expr → List Ir.Expr → Use → LowerM Ir.Code)
    (use : Use) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop) (n : Nat)
    (Inv : Nat → List U256 → Ir.Scope → Ir.Machine → Prop)
    (length : ∀ i vals s₀ m, Inv i vals s₀ m → vals.length = init.length)
    (start : ∀ s m, pre s m → count.eval c s.vars = BitVec.ofNat 256 n ∧ n < 2 ^ 256 ∧
      Inv 0 (init.map (·.eval c s.vars)) s m)
    (step : ∀ g₁, g.Le g₁ → g₁.nextVar = g.nextVar + 1 + init.length →
      Sat (turn (.var g.nextVar) ((List.range' (g.nextVar + 1) init.length).map .var)
        fun next => pure (.continue_ next)) g₁ fun body g₂ => ∀ g', g₂.Le g' →
        Does c body (Turn g.nextVar (List.range' (g.nextVar + 1) init.length) n Inv (post g'))
          (post g'))
    (after : ∀ g₂, g.Le g₂ → g.nextVar + 1 + init.length ≤ g₂.nextVar →
      Sat (use ((List.range' (g.nextVar + 1) init.length).map .var)) g₂ fun k g₃ =>
        Does c k (fun s m => ∃ s₀ vals, s = { s₀ with
          vars := s₀.vars.bind (List.range' (g.nextVar + 1) init.length) vals } ∧
          Inv n vals s₀ m) (post g₃)) :
    Sat (repeated count init turn use) g fun code g' => Does c code pre (post g') := by
  unfold repeated
  refine Sat.bind (Sat.freshVar' (Sat.bind (Sim.Sat.freshVars' init.length ?_)))
  have le₁ : g.Le { g with nextVar := g.nextVar + 1 + init.length } :=
    ⟨Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _), Nat.le_refl _, Nat.le_refl _,
      rfl⟩
  refine Sat.bind (Sat.le ((step _ le₁ rfl).mono fun body g₂ does le₂ => ?_))
  refine Sat.le (Sat.bind ((after g₂ (le₁.trans le₂) le₂.vars).mono fun k g₃ ran =>
    Sat.pure' fun le₃ => ?_))
  intro s m hp
  obtain ⟨counted, lt, inv⟩ := start s m hp
  simp only [Ir.Code.run]
  rw [counted, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  refine turns_inv s List.nodup_range' (fun mem => ?_)
    (fun i vals s₀ m inv => by rw [List.length_range']; exact length i vals s₀ m inv)
    (fun vals m inv => ran _ m ⟨s, vals, rfl, inv⟩) (does g₃ le₃) (fun v mem => ?_) n 0
    (Nat.zero_add n) _ m inv
  · simp only [List.mem_range'] at mem
    omega
  · simp only [List.mem_range'] at mem
    omega

end Omegyu.Compile.Codec
