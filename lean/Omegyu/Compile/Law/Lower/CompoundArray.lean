import Omegyu.Compile.Law.Lower.CompoundExpr

/-!
# Fixed arrays at an index known now

The code of a fixed array's value at an index that is a literal takes the
value's leaves from the array's (`index_lit_sat`), and the code of the
array with that value replaced puts the new leaves in their place
(`update_lit_sat`); from the count on, both panic with `0x32`, as the
source fails. A literal word of a source variable agrees with its value
(`Env.lit`).

Mutation, on a scratch copy of `index`: a literal index compared with the
count by `≤` instead of `<` is rejected by `index_lit_sat`; the unmutated
copy checks.
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- A fixed array with the value at an index replaced, or the failure of
an index from its count on: what `Expr.update` computes of its operands. -/
def updated {a : Ty} {n : Nat} {pos : 0 < n} (vs : (Ty.vector a n pos).denote) (j : U256)
    (v : a.denote) : Except Failure (Ty.vector a n pos).denote :=
  if j.toNat < n then pure ⟨vs.1.set j.toNat v, by simp [vs.2]⟩ else throw (.panic 0x32)

theorem eval_update {a : Ty} {n : Nat} {pos : 0 < n} (xs : Expr Ty.denote (.vector a n pos))
    (i : Expr Ty.denote .u256) (x : Expr Ty.denote a) (c : Context) :
    (Expr.update xs i x).eval c =
      xs.eval c >>= fun vs => i.eval c >>= fun j => x.eval c >>= fun v => updated vs j v := by
  simp only [Expr.eval, updated, dite_eq_ite]

/-- A literal that computes the word of an index is the index. -/
theorem Env.lit {c : Ir.Context} {Γ : Pairs Ty.denote Words} {ρ : Ir.Vars} {m : Ir.Machine}
    {lo : Nat} (env : Env c Γ ρ m lo) {j k : U256} (mem : ⟨.u256, j, [.lit k]⟩ ∈ Γ) : k = j := by
  have := env.word rfl mem
  simp only [Ir.Expr.eval, wordOf_uint] at this
  rw [this, BitVec.setWidth_eq]

namespace Setting

variable {S : Setting}

/-- The value of a fixed array at an index known now. -/
theorem index_lit_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {a : Ty} {n : Nat}
    {pos : 0 < n} {vs : (Ty.vector a n pos).denote} {j k : U256} {ws : List Ir.Expr}
    (mv : ⟨.vector a n pos, vs, ws⟩ ∈ Γ) (known : ∀ ρ m, Env S.c Γ ρ m S.floor → k = j)
    (below : Below Γ g.nextVar) {use : Use} {P : a.denote → State → Prop}
    {K : a.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (index a.size n ws (.lit k) use) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ r, (BinOp.index (p := pos)).eval vs j = .ok r → P r st)
        fun st => ((BinOp.index (p := pos)).eval vs j).bind (K · st) := by
  simp only [index]
  by_cases lt : k.toNat < n
  · rw [ite_eq_left lt]
    have inside : k.toNat < vs.1.length := by rw [vs.2]; exact lt
    refine (ok.apply ((below _ mv).sub fun _ mem => List.mem_of_mem_drop (List.mem_of_mem_take mem))
      (v := vs.1[k.toNat]) fun _ _ env => leaves_index (env _ mv) lt).mono
      fun code g' runs => ?_
    intro bound s st m env heap world hold scope
    have same := known _ _ env
    subst same
    have found : (BinOp.index (p := pos)).eval vs k = .ok vs.1[k.toNat] := by
      simp only [BinOp.eval, List.getElem?_eq_getElem inside]
      rfl
    rw [found]
    exact runs bound s st m env heap world (hold _ found) scope
  · rw [ite_eq_right lt]
    refine Sat.pure' fun bound s st m env heap world hold scope => ?_
    have same := known _ _ env
    subst same
    have none : vs.1[k.toNat]? = none := List.getElem?_eq_none (by rw [vs.2]; omega)
    have missing : (BinOp.index (p := pos)).eval vs k = .error (.panic 0x32) := by
      simp only [BinOp.eval, none]
      rfl
    rw [missing]
    exact final_panic _ _

/-- A fixed array with the value at an index known now replaced. -/
theorem update_lit_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {a : Ty} {n : Nat}
    {pos : 0 < n}
    {vs : (Ty.vector a n pos).denote} {j k : U256}
    {v : a.denote} {ws xs : List Ir.Expr} (mv : ⟨.vector a n pos, vs, ws⟩ ∈ Γ)
    (known : ∀ ρ m, Env S.c Γ ρ m S.floor → k = j) (mx : ⟨a, v, xs⟩ ∈ Γ) (below : Below Γ g.nextVar)
    {use : Use} {P : (Ty.vector a n pos).denote → State → Prop}
    {K : (Ty.vector a n pos).denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (update a.size n ws (.lit k) xs use) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ r, updated vs j v = .ok r → P r st)
        fun st => (updated vs j v).bind (K · st) := by
  simp only [update]
  by_cases lt : k.toNat < n
  · rw [ite_eq_left lt]
    have reads : Reads g.nextVar
        (ws.take (k.toNat * a.size) ++ xs ++ ws.drop ((k.toNat + 1) * a.size)) :=
      Reads.append (Reads.append ((below _ mv).sub fun _ mem => List.mem_of_mem_take mem)
        (below _ mx)) ((below _ mv).sub fun _ mem => List.mem_of_mem_drop mem)
    refine (ok.apply reads (v := ⟨vs.1.set k.toNat v, by simp [vs.2]⟩) fun _ _ env =>
      leaves_update (env _ mv) (env _ mx) lt).mono fun code g' runs => ?_
    intro bound s st m env heap world hold scope
    have same := known _ _ env
    subst same
    have replaced : updated vs k v = .ok ⟨vs.1.set k.toNat v, by simp [vs.2]⟩ := by
      simp only [updated, lt, ite_true]
      rfl
    rw [replaced]
    exact runs bound s st m env heap world (hold _ replaced) scope
  · rw [ite_eq_right lt]
    refine Sat.pure' fun bound s st m env heap world hold scope => ?_
    have same := known _ _ env
    subst same
    have missing : updated vs k v = .error (.panic 0x32) := by
      simp only [updated, lt, ite_false]
      rfl
    rw [missing]
    exact final_panic _ _

end Setting

end Omegyu.Compile.Sim
