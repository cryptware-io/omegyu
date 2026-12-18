import Omegyu.Compile.Law.Lower.OpsDivide

/-!
# Operations on wide integers, as lowered

An operation on wide integers takes the leaves of its operands, source
variables, and gives the leaves of its result to what uses them.  Its law
`Wide.*_lands` meets the framework through `lands_sat`: the operands' leaves
encode their values, and the code grows the state whatever they are
(`wideOp_tame`).  Successful lowering bounds each operation's counters.
A wide division may introduce a join. `Tame.monotone` provides its
freshness guarantee from the same continuation law as other operations.

Mutations checked on isolated copies of `Wide.binOp` and its law.
The originals check. For division the copy unfolds both operations
once to compare the choice of result directly.

| Change | Rejected by |
|---|---|
| Compute OR for `bitAnd` | `lower_lands`, at `bitAnd_lands` |
| Request the remainder for division, or the quotient for remainder | `lower_lands` |
| Reverse the dividend limbs before `byOne` | `lower_lands`, at `quotient_lands` |
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- Every use in the lowering proof preserves the variable and join
counters on the bound words that a wide division passes it. -/
theorem Tame.monotone {g : Lowering} {use : Use} (tame : Tame g use) : Wide.Monotone g use := by
  intro a g₁ k g₂ growth reads built
  have le := (tame a g₁ growth.le (fun e he => reads e he) k g₂ built).1
  exact ⟨le.vars, le.joins⟩

namespace Setting

variable (S : Setting)

/-- An operation on wide integers lowers to code that gives the leaves of its
result to what uses them, or fails as the operation does. -/
theorem wide_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {k : Nat} {β γ : Ty}
    (op : WideOp k β γ) {x : (Ty.wide k).denote} {y : β.denote} {xs ys : List Ir.Expr}
    (mx : ⟨.wide k, x, xs⟩ ∈ Γ) (my : ⟨β, y, ys⟩ ∈ Γ) (below : Below Γ g.nextVar)
    {use : Use} {P : γ.denote → State → Prop}
    {K : γ.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (Wide.lower op xs ys use) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (BinOp.wide op).eval x y = .ok v → P v st)
        fun st => ((BinOp.wide op).eval x y).bind (K · st) := by
  have out : ∀ M lo heap (v : γ.denote) ws, Leaves M lo heap γ v ws ↔ ws = γ.encode v := by
    cases op <;> exact fun _ _ _ _ _ => Iff.rfl
  have operand : ∀ M lo heap (v : β.denote) ws, Leaves M lo heap β v ws ↔ ws = β.encode v := by
    cases op <;> exact fun _ _ _ _ _ => Iff.rfl
  have rx : ReadsAll g.nextVar xs := below _ mx
  have ry : ReadsAll g.nextVar ys := below _ my
  refine lands_sat out ok below (u := use) (leaves := id) (fun _ => rfl)
    (wideOp_tame op rx ry ok.tame) fun _ _ built s m env => ?_
  have hx : xs.map (·.eval S.c s.vars) = Ty.encode (.wide k) x := env _ mx
  have hy : ys.map (·.eval S.c s.vars) = Ty.encode β y := (operand _ _ _ _ _).mp (env _ my)
  exact Wide.lower_lands op x y S.c s m built rx ry hx hy ok.tame.monotone

end Setting

end Omegyu.Compile.Sim
