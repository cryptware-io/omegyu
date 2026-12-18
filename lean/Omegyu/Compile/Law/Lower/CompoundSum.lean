import Omegyu.Compile.Law.Lower.CompoundExpr
import Omegyu.Compile.Law.Lower.LiteralValues

/-!
# Sums

The code of a sum's tests and projections reads the leaves of the sum that
is a source variable: its tag compared with an alternative's index
(`is_sat`), and the leaves of the alternative after the tag
(`payload_sat`).  Sum construction places the selected value between the
zero values of the other alternatives (`inj_sat`).

In isolated copies of `injected`, moving the selected value after the
remaining alternatives or omitting the first inactive alternative
breaks `injected_sat`. The unmodified copy passes.
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- The values of the alternatives of a value of one of them: zeros but
the one it holds. -/
theorem spread_inj : {τs : List Ty} → {τ : Ty} → (m : Member τs τ) → (x : τ.denote) →
    Choice.spread τs (m.inj x) = Values.set m (Values.zero τs) x
  | [_], _, .here, _ | _ :: _ :: _, _, .here, _ => rfl
  | _ :: σ :: τs, _, .there m, x => by
    simp only [Member.inj, Choice.spread, Values.set, Values.zero]
    rw [spread_inj (τs := σ :: τs) m x]
    rfl
  | [_], _, .there m, _ => nomatch m

/-- A member's index is below the number of members. -/
theorem Member.index_lt {τs : List Ty} {τ : Ty} (m : Member τs τ) : m.index < τs.length := by
  induction m with
  | here => simp [Member.index]
  | there _ ih => simp only [Member.index, List.length_cons]; omega

/-- The tag of a sum of fewer than `2 ^ 256` alternatives tells its
alternative. -/
theorem tag_eq_iff {τs : List Ty} {τ : Ty} (count : τs.length < 2 ^ 256) (m : Member τs τ)
    (v : Choice τs) :
    BitVec.ofNat 256 (Choice.index τs v) = BitVec.ofNat 256 m.index ↔
      Choice.index τs v = m.index := by
  have index := Choice.index_le τs v
  have member := Member.index_lt m
  constructor
  · intro same
    have := congrArg BitVec.toNat same
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
  · intro same
    rw [same]

namespace Setting

variable {S : Setting}

/-- The value of an alternative of a sum that is a source variable. -/
theorem payload_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {τs : List Ty} {ns : List String}
    {l : String} {τ : Ty} (m : Member τs τ) {v : Choice τs} {ws : List Ir.Expr}
    (mx : ⟨.sum τs ns l, v, ws⟩ ∈ Γ) (below : Below Γ g.nextVar) {use : Use}
    {P : τ.denote → State → Prop} {K : τ.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (unOp (UnOp.payload (ns := ns) (l := l) m) ws use) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ r, (UnOp.payload (ns := ns) (l := l) m).eval v = .ok r → P r st)
        fun st => ((UnOp.payload (ns := ns) (l := l) m).eval v).bind (K · st) := by
  simp only [unOp]
  refine (ok.apply ((below _ mx).sub fun _ mem => List.mem_of_mem_drop (mem_memberLeaves m mem))
    (v := Values.get m (Choice.spread τs v)) fun _ _ env => ?_).mono fun _ _ runs =>
      runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
  exact leavesAll_get m _ (ws.drop 1) (by rw [List.map_drop, List.drop_one]; exact (env _ mx).2)

/-- Whether a sum that is a source variable holds an alternative: its tag
is the alternative's index. -/
theorem is_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {τs : List Ty} {ns : List String}
    {l : String} {τ : Ty} (m : Member τs τ) {v : Choice τs}
    {ws : List Ir.Expr} (mx : ⟨.sum τs ns l, v, ws⟩ ∈ Γ) (below : Below Γ g.nextVar) {use : Use}
    {P : Ty.bool.denote → State → Prop}
    {K : Ty.bool.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (unOp (UnOp.is (ns := ns) (l := l) m) ws use) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ r, (UnOp.is (ns := ns) (l := l) m).eval v = .ok r → P r st)
        fun st => ((UnOp.is (ns := ns) (l := l) m).eval v).bind (K · st) := by
  simp only [unOp]
  refine Sat.bind (oneWord_sat fun x hx => ?_)
  cases ws with
  | nil => cases hx
  | cons y rest =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hx
    subst hx
    have reads : Reads g.nextVar [y] :=
      (below _ mx).sub fun _ mem => by
        rw [List.mem_singleton.mp mem]
        exact List.mem_cons_self
    refine (ok.apply (Reads.bin reads (Reads.lit _ _))
      (v := decide (Choice.index τs v = m.index)) fun ρ _ env =>
        (rep_word rfl).mpr ⟨_, rfl, ?_⟩).mono fun _ _ runs =>
          runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
    have tag : y.eval S.c ρ = BitVec.ofNat 256 (Choice.index τs v) := by
      have head := (env _ mx).1.1
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at head
      exact head
    simp only [Ir.Expr.eval, Ir.Op2.eval, tag, wordOf_bool]
    congr 1
    by_cases same : Choice.index τs v = m.index
    · simp [same]
    · have differ := mt (tag_eq_iff (env _ mx).1.2 m v).mp same
      simp [same, differ]

/-- Supply zero values for the other alternatives, retaining the selected
value across any allocations those zeros require. -/
theorem injected_sat {τs : List Ty} {τ : Ty} (m : Member τs τ)
    {Γ : Pairs Ty.denote Words} {g : Lowering} {x : τ.denote} {ws : List Ir.Expr}
    (mx : ⟨τ, x, ws⟩ ∈ Γ) (below : Below Γ g.nextVar) {use : Use}
    {P : State → Prop} {R : State → Except Failure (S.β × State)}
    (cont : ∀ ys g₁, g.Le g₁ → Reads g₁.nextVar ys → Sat (use ys) g₁ fun k g₂ =>
      S.Runs (⟨.tuple τs, Values.set m (Values.zero τs) x, ys⟩ :: Γ) g₂.scratch k P R) :
    Sat (injected m ws use) g fun k g' => S.Runs Γ g'.scratch k P R := by
  induction m generalizing Γ g use with
  | @here τ ts =>
    simp only [injected]
    refine Builds.run (builds_all S.c ts S.floor (Values.zero ts)) below fun ys g₁ le reads => ?_
    refine (cont _ _ le (Reads.append ((below _ mx).mono le.vars) reads)).mono
      fun _ _ runs => runs.weaken ?_
    intro ρ m env
    have prior : Env S.c Γ ρ m S.floor := fun p mem => env p (List.mem_cons_of_mem _ mem)
    exact prior.cons (leaves_cons (prior _ mx) (env _ List.mem_cons_self))
  | @there σ τ ts m ih =>
    simp only [injected]
    refine Builds.run (builds_constant S.c σ S.floor σ.zero) below fun ys g₁ le reads => ?_
    refine ih (List.mem_cons_of_mem _ mx) (Below.cons reads (below.mono le.vars))
      fun zs g₂ more rz => ?_
    refine (cont _ _ (le.trans more) (Reads.append (reads.mono more.vars) rz)).mono
      fun _ _ runs => runs.weaken ?_
    intro ρ mach env
    have prior : Env S.c Γ ρ mach S.floor :=
      fun p mem => env p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
    exact prior.cons (leaves_cons (env _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (env _ List.mem_cons_self))

/-- The tag names the selected alternative and the payload represents
the source sum, including dynamically allocated members. -/
theorem inj_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {τs : List Ty} {ns : List String}
    {l : String} {τ : Ty} (m : Member τs τ)
    {x : τ.denote} {ws : List Ir.Expr}
    (mx : ⟨τ, x, ws⟩ ∈ Γ) (below : Below Γ g.nextVar) {use : Use}
    {P : (Ty.sum τs ns l).denote → State → Prop}
    {K : (Ty.sum τs ns l).denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (unOp (UnOp.inj (ns := ns) (l := l) m) ws use) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ r, (UnOp.inj (ns := ns) (l := l) m).eval x = .ok r → P r st)
        fun st => ((UnOp.inj (ns := ns) (l := l) m).eval x).bind (K · st) := by
  simp only [unOp, sumOnly]
  refine Sat.bind (Sat.ite' (fun _ => Sat.throw') fun one => Sat.pure' ?_)
  have few := Ty.few_of_tagWords (Decidable.of_not_not one)
  refine injected_sat m mx below fun ys g₁ le reads => ?_
  refine (ok _ g₁ le (Codec.Reads.cons.mpr ⟨Codec.Reads.lit m.index, reads⟩)).mono ?_
  intro code g₂ runs
  refine ((runs (m.inj x)).weaken ?_).conv (fun _ hold => hold _ rfl) fun _ _ => rfl
  intro ρ mach env
  have prior : Env S.c Γ ρ mach S.floor := fun p mem => env p (List.mem_cons_of_mem _ mem)
  refine prior.cons ?_
  simp only [Rep, List.map_cons, Leaves, List.head?_cons, List.tail_cons, Member.index_inj,
    spread_inj, lit, Ir.Expr.eval, few, true_and]
  exact env _ List.mem_cons_self

end Setting

end Omegyu.Compile.Sim
