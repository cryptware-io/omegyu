import Omegyu.Compile.Law.Lower.CompoundLeaves
import Omegyu.Compile.Law.Lower.Expr

/-!
# Expressions on compound values

The code of an expression that builds or takes apart a tuple computes the
leaves of its value without code: a pair is the leaves of its members in
turn (`cons_ok`), a member is where `memberLeaves` takes it (`get_ok`), a
tuple with a member replaced is what `replaceMember` puts together
(`set_ok`), and a tuple of values of one type is a fixed array of them
(`ofTuple_sat`).  Each `_ok`
lemma is a case of `Setting.expr_ok`, from the operands' `ExprOk`; each
`_sat` lemma has its operands as source variables of `Γ`.
-/

namespace Omegyu.Compile.Sim

open LowerM

theorem Reads.sub {n : Nat} {ws ws' : List Ir.Expr} (reads : Reads n ws)
    (sub : ∀ e ∈ ws', e ∈ ws) : Reads n ws' :=
  fun e mem => reads e (sub e mem)

namespace Setting

variable {S : Setting}

/-! ### Tuples -/

/-- A pair of source variables is the leaves of the one, then the other's. -/
theorem cons_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {a : Ty} {as : List Ty}
    {ns : List String} {u : a.denote}
    {w : Values as} {xs ys : List Ir.Expr} (mx : ⟨a, u, xs⟩ ∈ Γ) (my : ⟨.tuple as, w, ys⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {use : Use} {P : (Ty.tuple (a :: as) ns).denote → State → Prop}
    {K : (Ty.tuple (a :: as) ns).denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (use (xs ++ ys)) g fun code g' => S.Runs Γ g'.scratch code (P (u, w)) (K (u, w)) :=
  ok.apply (Reads.append (below _ mx) (below _ my)) (v := (u, w)) fun _ _ env =>
    leaves_cons (env _ mx) (env _ my)

/-- The code of a pair computes it. -/
theorem cons_ok {Γ : Pairs Ty.denote Words} {a : Ty} {as : List Ty} {ns : List String}
    {x₁ : Expr Ty.denote a}
    {x₂ : Expr Words a}
    {y₁ : Expr Ty.denote (.tuple as)} {y₂ : Expr Words (.tuple as)}
    (okx : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' x₁ x₂)
    (oky : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' y₁ y₂) :
    S.ExprOk Γ (.cons (ns := ns) x₁ y₁) (.cons x₂ y₂) := by
  intro g use P K tail ready below ok
  simp only [expr]
  refine (seq_ok okx oky ready below (fun xs ys => use (xs ++ ys)) (fun u w => P (u, w))
    (fun u w => K (u, w)) fun Γ' g' u w xs ys mx my sub below' le =>
      cons_sat mx my below' ((ok.mono le).weaken sub)).mono
    fun code g' runs => runs.conv (fun st hold u hu w hw => hold _ ?_) fun st _ => ?_
  · simp only [Expr.eval, hu, hw]
    rfl
  · simp only [Expr.eval]
    cases x₁.eval S.ctx <;> try rfl
    cases y₁.eval S.ctx <;> rfl

/-- A member of a tuple that is a source variable. -/
theorem get_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {τs : List Ty} {ns : List String}
    {τ : Ty} (m : Member τs τ) {u : Values τs} {ws : List Ir.Expr}
    (mx : ⟨.tuple τs ns, u, ws⟩ ∈ Γ) (below : Below Γ g.nextVar) {use : Use}
    {P : τ.denote → State → Prop} {K : τ.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (use (memberLeaves m ws)) g fun code g' =>
      S.Runs Γ g'.scratch code (P (Values.get m u)) (K (Values.get m u)) :=
  ok.apply ((below _ mx).sub fun _ mem => mem_memberLeaves m mem) fun _ _ env =>
    leavesAll_get m u ws (env _ mx)

/-- The code of a member of a tuple computes it. -/
theorem get_ok {Γ : Pairs Ty.denote Words} {τs : List Ty} {ns : List String} {τ : Ty}
    (m : Member τs τ) {x₁ : Expr Ty.denote (.tuple τs ns)} {x₂ : Expr Words (.tuple τs ns)}
    (okx : S.ExprOk Γ x₁ x₂) : S.ExprOk Γ (.get m x₁) (.get m x₂) := by
  intro g use P K tail ready below ok
  simp only [expr]
  refine (okx g (fun ws => use (memberLeaves m ws)) (fun u => P (Values.get m u))
    (fun u => K (Values.get m u)) false ready below fun ws g₁ le reads => ?_).mono
    fun code g' runs => runs.conv (fun st hold u hu => hold _ ?_) fun st _ => ?_
  · exact Sat.forall (someOf _) fun u' => get_sat m (ns := ns) (u := u') List.mem_cons_self
      (Below.cons reads (below.mono le.vars))
      ((ok.mono le).weaken fun _ mem => List.mem_cons_of_mem _ mem)
  · simp only [Expr.eval, hu]
    rfl
  · simp only [Expr.eval]
    cases x₁.eval S.ctx <;> rfl

/-- A tuple with a member replaced, of source variables. -/
theorem set_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {τs : List Ty} {ns : List String}
    {τ : Ty} (m : Member τs τ)
    {u : Values τs} {w : τ.denote} {ws xs : List Ir.Expr} (mx : ⟨.tuple τs ns, u, ws⟩ ∈ Γ)
    (my : ⟨τ, w, xs⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {use : Use} {P : (Ty.tuple τs ns).denote → State → Prop}
    {K : (Ty.tuple τs ns).denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (use (replaceMember m ws xs)) g fun code g' =>
      S.Runs Γ g'.scratch code (P (Values.set m u w)) (K (Values.set m u w)) := by
  refine ok.apply (Reads.sub (Reads.append (below _ mx) (below _ my)) fun e mem => ?_)
    fun _ _ env => leavesAll_set m u w ws xs (env _ mx) (env _ my)
  rcases mem_replaceMember m mem with inW | inX
  · exact List.mem_append_left _ inW
  · exact List.mem_append_right _ inX

/-- The code of a tuple with a member replaced computes it. -/
theorem set_ok {Γ : Pairs Ty.denote Words} {τs : List Ty} {ns : List String} {τ : Ty}
    (m : Member τs τ)
    {x₁ : Expr Ty.denote (.tuple τs ns)}
    {x₂ : Expr Words (.tuple τs ns)} {y₁ : Expr Ty.denote τ} {y₂ : Expr Words τ}
    (okx : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' x₁ x₂)
    (oky : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' y₁ y₂) :
    S.ExprOk Γ (.set m x₁ y₁) (.set m x₂ y₂) := by
  intro g use P K tail ready below ok
  simp only [expr]
  refine (seq_ok okx oky ready below (fun ws xs => use (replaceMember m ws xs))
    (fun u w => P (Values.set m u w)) (fun u w => K (Values.set m u w))
    fun Γ' g' u w xs ys mx my sub below' le =>
      set_sat m mx my below' ((ok.mono le).weaken sub)).mono
    fun code g' runs => runs.conv (fun st hold u hu w hw => hold _ ?_) fun st _ => ?_
  · simp only [Expr.eval, hu, hw]
    rfl
  · simp only [Expr.eval]
    cases x₁.eval S.ctx <;> try rfl
    cases y₁.eval S.ctx <;> rfl

/-- Tuples of `n` values of one type as fixed arrays: the same leaves. -/
theorem ofTuple_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {τs : List Ty} {a : Ty} {n : Nat}
    {pos : 0 < n}
    (same : τs = List.replicate n a) {u : Values τs}
    {ws : List Ir.Expr} (mx : ⟨.tuple τs, u, ws⟩ ∈ Γ) (below : Below Γ g.nextVar) {use : Use}
    {P : (Ty.vector a n pos).denote → State → Prop}
    {K : (Ty.vector a n pos).denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (unOp (UnOp.ofTuple (p := pos) same) ws use) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (UnOp.ofTuple (p := pos) same).eval u = .ok v → P v st)
        fun st => ((UnOp.ofTuple (p := pos) same).eval u).bind (K · st) := by
  subst same
  simp only [unOp]
  refine (ok.apply (below _ mx) fun _ _ env => ?_).mono fun _ _ runs =>
    runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
  exact leavesAll_replicate n u _ (env _ mx)

end Setting

end Omegyu.Compile.Sim
