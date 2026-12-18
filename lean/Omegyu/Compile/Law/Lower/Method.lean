import Omegyu.Compile.Law.Lower.Body
import Omegyu.Compile.Law.Codec.Decode
import Omegyu.Compile.Law.Codec.Returned

/-!
# Methods

`method_ok`: the code of a method refuses ether the method
does not take, reads its arguments, runs its body and returns its result
encoded, as `Contract.call` does once the selector names the method
(`answer`).  Reading the arguments from the call data is the codec's: the
theorem takes its law (`DecodeOk`) as a premise.  `Codec.returned_ok`
covers all results, measuring dynamic values when needed.

Mutation the proof rejects, on 2026-12-13, made to a copy of `method` with
the proof's text unchanged (the copy unchanged passes):

| Change | Rejected by |
|---|---|
| no value check on a method that is not payable (`body` for `rejectValue body`) | `method_ok` |

The codec's checks, the length of the call data for the arguments and the
validity of each word (`validated`), are its law's (`DecodeOk`): a
mutation of them falsifies that premise, not a proof here.
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- The source's answer to a call once its selector names a method:
refused when it carries ether the method does not take or arguments
`Values.read` refuses, otherwise the method's run and its result
encoded. -/
def answer (m : Method) (ctx : Context) (data : ByteArray) (s : State) :
    Except Failure (ByteArray × State) := do
  if !m.payable && ctx.callvalue ≠ 0 then throw .refused
  let some args := Values.read m.params data 4 | throw .refused
  let (result, s) ← m.call args ctx s
  return (wordBytes (Values.encode [m.result] (result, ())), s)

namespace Setting

variable {S : Setting}

/-- A function's statement at words of its arguments, each a source
variable's, is related to its statement at their values. -/
theorem applied_sat {result : Ty} {Γ' : Pairs Ty.denote Words} {g : Lowering}
    {Q : Stmt Words result → Lowering → Prop} :
    {params : List Ty} → {f₁ : Fn Ty.denote params result} → {f₂ : Fn Words params result} →
    {Γ : Pairs Ty.denote Words} → {each : List (List Ir.Expr)} → {vs : Values params} →
    Fn.Related Γ f₁ f₂ → (∀ q ∈ Γ, q ∈ Γ') → Each Γ' params each vs →
    (∀ Γr s₂, (∀ q ∈ Γr, q ∈ Γ') → Stmt.Related Γr (Fn.apply f₁ vs) s₂ → Q s₂ g) →
    Sat (applied f₂ each) g Q
  | [], _, f₂, Γ, [], (), rel, sub, .nil, cont => Sat.pure' (cont Γ f₂ sub rel)
  | _ :: _, _, f₂, _, ws :: rest, (v, _), rel, sub, .cons mem each, cont => by
    show Sat (applied (f₂ ws) rest) g Q
    refine applied_sat (rel v ws) (fun q m => ?_) each cont
    rcases List.mem_cons.mp m with rfl | m
    · exact mem
    · exact sub q m

/-- The installed layout covers the function at any arguments. -/
theorem Fn.roots_apply {decls : List FieldDecl} {result : Ty} {P : Ty → Prop} :
    {params : List Ty} → {f₁ : Fn Ty.denote params result} → {f₀ : Fn Blank params result} →
    {Γ : Pairs Ty.denote Blank} → Fn.Related Γ f₁ f₀ →
    Stmt.gather Stmt.touched (Fn.blank f₀) ⊆ decls →
    (∀ τ ∈ Stmt.gather Stmt.requested (Fn.blank f₀), P τ) →
    (vs : Values params) → (Fn.apply f₁ vs).RootsIn decls P
  | [], _, _, _, rel, placed, bound, () => Stmt.roots_of_related rel placed bound
  | _ :: _, _, _, _, rel, placed, bound, (v, vs) => Fn.roots_apply (rel v ()) placed bound vs

/-- The source's answer to a call that may carry its ether: refused
unless `Values.read` reads the arguments, then the method's run. -/
theorem answer_pays (m : Method) (ctx : Context) (data : ByteArray) (s : State)
    (pays : (!m.payable && decide (ctx.callvalue ≠ 0)) = false) :
    answer m ctx data s = withRead m.params data fun vs => (m.call vs ctx s).bind fun r =>
      .ok (wordBytes (Values.encode [m.result] (r.1, ())), r.2) := by
  simp only [answer, withRead, pays, Bool.false_eq_true, ↓reduceIte]
  cases Values.read m.params data 4 with
  | none => rfl
  | some vs =>
    show (m.call vs ctx s).bind _ = (m.call vs ctx s).bind _
    cases m.call vs ctx s <;> rfl

/-- The code of a method does what the source's answer to
a call it is routed to does, given the codec's law of reading its
arguments. -/
theorem method_ok (m : Method) (decode : S.call.DecodeOk m.params) (uniform : m.Uniform)
    (placed : Stmt.gather Stmt.touched (Fn.blank m.body) ⊆ S.l.decls)
    (bound : ∀ τ ∈ Stmt.gather Stmt.requested (Fn.blank m.body), Constants S.ctx S.c τ)
    (g : Lowering) (ready : S.Ready g) :
    Sat (method m) g fun code g' =>
      S.c.calldata.size < 2 ^ 64 → 4 ≤ S.c.calldata.size → S.call.Runs [] g'.scratch code
        (fun st => m.payable = true ∨ S.ctx.callvalue = 0 →
          ∀ args, Values.read m.params S.c.calldata 4 = some args →
          (Fn.apply m.body args).indexed.Covered (Places S.l S.used)
            (Interacts (World S.l S.used S.models) S.ctx S.c.toChildren) S.ctx st)
        (answer m S.ctx S.c.calldata) := by
  unfold method
  refine Sat.bind ((decode [] g _
    (fun vs st => (Fn.apply m.body vs).indexed.Covered (Places S.l S.used)
      (Interacts (World S.l S.used S.models) S.ctx S.c.toChildren) S.ctx st)
    (fun vs st => (m.call vs S.ctx st).bind fun r =>
      .ok (wordBytes (Values.encode [m.result] (r.1, ())), r.2))
    ⟨ready.1, ready.2, ready.3⟩ (fun _ m => by cases m) ?_).mono fun body g' runs =>
      Sat.pure' fun small long => ?_)
  · intro Γ' each vs g₁ sub le₁ below₁ each'
    refine Sat.bind (applied_sat (uniform Ty.denote Words) (fun _ m => by cases m) each'
      fun Γr s₂ sub' rel => ?_)
    have roots := Fn.roots_apply (uniform Ty.denote Blank) placed bound vs
    refine (stmt_ok rel.indexed S.call rfl roots.indexed Γr
      (fun _ h => h) g₁ (returned m.result) (fun _ _ => True) _
      ⟨(ready.mono le₁).1, (ready.mono le₁).2, (ready.mono le₁).3⟩
      (fun p mem => below₁ p (sub' p mem))
      (Codec.returned_ok Γr g₁)).mono fun code g₂ runs =>
        (runs.weaken fun _ _ env => env.mono sub').conv
          (fun _ h => ⟨h, fun _ _ _ => trivial⟩) fun _ _ => rfl
  · intro bound s st mach env heap world pre scope
    have values := fun h : m.payable = true ∨ S.ctx.callvalue = 0 =>
      runs small long bound s st mach env heap world (pre h) scope
    cases payable : m.payable
    · have value : (Ir.Expr.env .callvalue).eval S.c s.vars = S.ctx.callvalue :=
        S.facts.callvalue
      simp only [Bool.false_eq_true, ↓reduceIte, rejectValue, Ir.Code.run, value]
      by_cases free : S.ctx.callvalue = 0
      · simp only [free, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [answer_pays m _ _ _ (by simp only [payable, free, ne_eq, not_true_eq_false,
            decide_false, Bool.and_false])]
        exact values (.inr free)
      · simp only [free, ne_eq, not_false_eq_true, ↓reduceIte]
        have refused : answer m S.ctx S.c.calldata st = .error .refused := by
          simp only [answer, payable, free, ne_eq, not_false_eq_true, decide_true,
            Bool.not_false, Bool.and_self, ↓reduceIte]
          rfl
        rw [refused, run_revertEmpty]
        exact .inr rfl
    · simp only [↓reduceIte]
      rw [answer_pays m _ _ _ (by simp only [payable, Bool.not_true, Bool.false_and])]
      exact values (.inl payable)

end Setting

end Omegyu.Compile.Sim
