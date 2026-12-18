import Omegyu.Compile.Law.Lower.CompoundLeaves

/-!
# Argument lists

A lowered argument is a source variable, possibly with pointers into
memory. Flattening the list preserves the representation of every
component and the order in which the ABI writer expects them.

On isolated copies, reversing the leaves in `Each.cons` broke
`Each.leaves` and `Each.reads`. Making `args` append the
first argument after the rest broke `Setting.args_sat`. Both unchanged
copies checked.
-/

namespace Omegyu.Compile.Sim

/-- The words of some values, each a source variable's. -/
inductive Each (Γ : Pairs Ty.denote Words) : (τs : List Ty) → List (List Ir.Expr) → Values τs →
    Prop
  | nil : Each Γ [] [] ()
  | cons {τ : Ty} {τs : List Ty} {v : τ.denote} {ws : List Ir.Expr} {each : List (List Ir.Expr)}
    {vs : Values τs} : ⟨τ, v, ws⟩ ∈ Γ → Each Γ τs each vs → Each Γ (τ :: τs) (ws :: each) (v, vs)

theorem Each.mono {Γ Γ' : Pairs Ty.denote Words} (sub : ∀ p ∈ Γ, p ∈ Γ') :
    {τs : List Ty} → {each : List (List Ir.Expr)} → {vs : Values τs} →
      Each Γ τs each vs → Each Γ' τs each vs
  | [], _, _, .nil => .nil
  | _ :: _, _, _, .cons mem rest => .cons (sub _ mem) (Each.mono sub rest)

theorem Each.length {Γ : Pairs Ty.denote Words} : {τs : List Ty} → {each : List (List Ir.Expr)} →
    {vs : Values τs} → Each Γ τs each vs → each.length = τs.length
  | [], _, _, .nil => rfl
  | _ :: _, _, _, .cons _ rest => by rw [List.length_cons, List.length_cons, rest.length]

theorem Each.leaves {c : Ir.Context} {ρ : Ir.Vars} {m : Ir.Machine} {lo : Nat}
    {Γ : Pairs Ty.denote Words} (env : Env c Γ ρ m lo) :
    {τs : List Ty} → {each : List (List Ir.Expr)} → {vs : Values τs} →
      Each Γ τs each vs → LeavesAll m.memory lo m.heap τs vs (each.flatten.map (·.eval c ρ))
  | [], _, _, .nil => rfl
  | _ :: _, _, _, .cons mem rest => by
    rw [List.flatten_cons]
    exact leaves_cons (ns := []) (env _ mem) (Each.leaves env rest)

theorem Each.reads {n : Nat} {Γ : Pairs Ty.denote Words} (below : Below Γ n) :
    {τs : List Ty} → {each : List (List Ir.Expr)} → {vs : Values τs} →
      Each Γ τs each vs → Reads n each.flatten
  | [], _, _, .nil => fun _ h => nomatch h
  | _ :: _, _, _, .cons mem rest => by
    rw [List.flatten_cons]
    exact Reads.append (below _ mem) (Each.reads below rest)

end Omegyu.Compile.Sim
