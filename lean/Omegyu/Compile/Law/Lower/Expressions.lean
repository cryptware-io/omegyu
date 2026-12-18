import Omegyu.Compile.Law.Lower.AbiEncode
import Omegyu.Compile.Law.Lower.Conditional
import Omegyu.Compile.Law.Lower.Dynamic
import Omegyu.Compile.Law.Lower.ByteWord
import Omegyu.Compile.Law.Lower.Array
import Omegyu.Compile.Law.Lower.OpsWide
import Omegyu.Compile.Law.Lower.Ops
import Omegyu.Compile.Law.Lower.CompoundEqual
import Omegyu.Compile.Law.Lower.CompoundSum
import Omegyu.Compile.Law.Lower.CompoundUpdate

/-!
# Expressions

`Setting.expr_ok`: the code of every expression computes
its value, by induction along `Expr.Related`.  An operation is its law at
source variables (`Arith.lean`, `Ops*.lean`, `Compound*.lean`), lifted to
operands that are expressions by `un_ok` and `bin_ok`: the operands' code
runs first and leaves their values as source variables.
-/

namespace Omegyu.Compile.Sim

open LowerM

namespace Setting

variable {S : Setting}

/-- An operation of one operand, from its law at a source variable. -/
theorem un_ok {Γ : Pairs Ty.denote Words} {a b : Ty} {op : UnOp a b} {x₁ : Expr Ty.denote a}
    {x₂ : Expr Words a} (okx : S.ExprOk Γ x₁ x₂)
    (sat : ∀ (Γ' : Pairs Ty.denote Words) (g : Lowering) (u : a.denote) (xs : List Ir.Expr)
      (use : Use) (P : b.denote → State → Prop)
      (K : b.denote → State → Except Failure (S.β × State)),
      ⟨a, u, xs⟩ ∈ Γ' → Below Γ' g.nextVar → S.UseOk Γ' g use P K →
      Sat (unOp op xs use) g fun code g' => S.Runs Γ' g'.scratch code
        (fun st => ∀ v, op.eval u = .ok v → P v st) fun st => (op.eval u).bind (K · st)) :
    S.ExprOk Γ (.un op x₁) (.un op x₂) := by
  intro g use P K tail ready below ok
  simp only [expr]
  refine (okx g _ (fun u st => ∀ v, op.eval u = .ok v → P v st)
    (fun u st => (op.eval u).bind (K · st)) false ready below ?_).mono
      fun code g' runs => Runs.bind runs
  intro xs g₁ le₁ reads
  refine Sat.forall (someOf a) fun u => ?_
  exact sat _ g₁ u xs use P K List.mem_cons_self (Below.cons reads (below.mono le₁.vars))
    ((ok.mono le₁).weaken fun _ mem => List.mem_cons_of_mem _ mem)

/-- An operation of two operands lowered as `body`, from its law at source
variables. -/
theorem bin_ok {Γ : Pairs Ty.denote Words} {a b c : Ty} {op : BinOp a b c}
    {x₁ : Expr Ty.denote a} {x₂ : Expr Words a} {y₁ : Expr Ty.denote b} {y₂ : Expr Words b}
    (okx : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' x₁ x₂)
    (oky : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' y₁ y₂)
    (body : List Ir.Expr → List Ir.Expr → Use → LowerM Ir.Code)
    (code : ∀ use tail, expr (.bin op x₂ y₂) use tail =
      expr x₂ fun xs => expr y₂ fun ys => body xs ys use)
    (sat : ∀ (Γ' : Pairs Ty.denote Words) (g : Lowering) (u : a.denote) (w : b.denote)
      (xs ys : List Ir.Expr) (use : Use) (P : c.denote → State → Prop)
      (K : c.denote → State → Except Failure (S.β × State)),
      ⟨a, u, xs⟩ ∈ Γ' → ⟨b, w, ys⟩ ∈ Γ' → Below Γ' g.nextVar → S.UseOk Γ' g use P K →
      Sat (body xs ys use) g fun code g' => S.Runs Γ' g'.scratch code
        (fun st => ∀ v, op.eval u w = .ok v → P v st) fun st => (op.eval u w).bind (K · st)) :
    S.ExprOk Γ (.bin op x₁ y₁) (.bin op x₂ y₂) := by
  intro g use P K tail ready below ok
  rw [code]
  exact (seq_ok okx oky ready below _ (fun u w st => ∀ v, op.eval u w = .ok v → P v st)
    (fun u w st => (op.eval u w).bind (K · st))
    fun Γ'' g' u w xs ys mx my sub' below' le => sat Γ'' g' u w xs ys use P K mx my below'
      ((ok.mono le).weaken sub')).mono fun code g' runs => Runs.bind₂ runs

/-- The law of an operation on operands of one word, at any leaves. -/
theorem operands_sat {a b c : Ty} {op : BinOp a b c}
    (sat : ∀ (Γ' : Pairs Ty.denote Words) (g : Lowering) (u : a.denote) (w : b.denote)
      (x y : Ir.Expr) (use : Use) (P : c.denote → State → Prop)
      (K : c.denote → State → Except Failure (S.β × State)),
      ⟨a, u, [x]⟩ ∈ Γ' → ⟨b, w, [y]⟩ ∈ Γ' → Below Γ' g.nextVar → S.UseOk Γ' g use P K →
      Sat (binOp op x y fun r => use [r]) g fun code g' => S.Runs Γ' g'.scratch code
        (fun st => ∀ v, op.eval u w = .ok v → P v st) fun st => (op.eval u w).bind (K · st))
    (Γ' : Pairs Ty.denote Words) (g : Lowering) (u : a.denote) (w : b.denote)
    (xs ys : List Ir.Expr) (use : Use) (P : c.denote → State → Prop)
    (K : c.denote → State → Except Failure (S.β × State))
    (mx : ⟨a, u, xs⟩ ∈ Γ') (my : ⟨b, w, ys⟩ ∈ Γ') (below : Below Γ' g.nextVar)
    (ok : S.UseOk Γ' g use P K) :
    Sat (oneWord "an operation" xs >>= fun x => oneWord "an operation" ys >>= fun y =>
      binOp op x y fun r => use [r]) g fun code g' => S.Runs Γ' g'.scratch code
        (fun st => ∀ v, op.eval u w = .ok v → P v st) fun st => (op.eval u w).bind (K · st) := by
  refine Sat.bind (oneWord_sat fun x hx => Sat.bind (oneWord_sat fun y hy => ?_))
  subst hx hy
  exact sat Γ' g u w x y use P K mx my below ok

/-- The code of an expression computes its value. -/
theorem expr_ok {Γ : Pairs Ty.denote Words} {τ : Ty} {e₁ : Expr Ty.denote τ} {e₂ : Expr Words τ}
    (rel : Expr.Related Γ e₁ e₂) :
    ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' e₁ e₂ := by
  induction rel generalizing S with
  | var mem =>
    intro Γ' sub g use P K tail ready below ok
    exact (ok.apply (below _ (sub _ mem)) fun ρ m env => env _ (sub _ mem)).mono
      fun _ _ runs => runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
  | const v =>
    intro Γ' _
    exact literal_ok v
  | env v =>
    intro Γ' sub g use P K tail ready below ok
    simp only [expr]
    obtain ⟨e, he⟩ := envExpr_env v
    refine (ok.apply (he ▸ Reads.env _ e) fun ρ m env => (rep_word (envVar_word v)).mpr
      ⟨_, rfl, envExpr_eval S.facts v ρ⟩).mono
      fun _ _ runs => runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
  | @envHash op x₁ x₂ _ ih =>
    intro Γ' sub g use P K tail ready below ok
    simp only [expr]
    refine (ih (S := S) Γ' sub g _
      (fun i st => P (op.eval S.ctx.toEnv i) st)
      (fun i st => K (op.eval S.ctx.toEnv i) st) false ready below ?_).mono
      fun code g' runs => runs.conv ?_ ?_
    · intro ws g₁ le reads
      refine Sat.bind (oneWord_sat fun x hx => ?_)
      subst hx
      have free : Reads g₁.nextVar [.input (hashInput op) x] := by
        intro w mem v h
        cases List.mem_singleton.mp mem
        exact reads x List.mem_cons_self v h
      refine Sat.forall (0 : U256) fun i => ?_
      refine ((ok.mono le).weaken (fun _ mem => List.mem_cons_of_mem _ mem)).apply
        free fun ρ m env => ?_
      change [_] = [_]
      have index : x.eval S.c ρ = i := env.word rfl List.mem_cons_self
      simp [Ir.Expr.eval, index, hashInput_eval S.facts]
      exact (BitVec.setWidth_eq _).symm
    · intro st hold i hi
      apply hold
      rw [Expr.eval, hi]
      rfl
    · intro st _
      rw [Expr.eval]
      cases x₁.eval S.ctx <;> rfl
  | un op rx ih =>
    intro Γ' sub
    have okx := ih (S := S) Γ' sub
    cases op with
    | not => exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => not_sat mx below ok
    | complement t =>
      exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => complement_sat t mx below ok
    | cast s t => exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => cast_sat s t mx below ok
    | fit s t => exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => fit_sat s t mx below ok
    | neg => exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => neg_sat mx below ok
    | addressToUint =>
      exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => addressToUint_sat mx below ok
    | uintToAddress =>
      exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => uintToAddress_sat mx below ok
    | boolToUint => exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => boolToUint_sat mx below ok
    | stringToBytes | bytesToString =>
      exact un_ok okx fun _ _ x _ _ _ _ mx below ok =>
        (ok.apply (v := x) (below _ mx) fun _ _ env => env _ mx).mono
          fun _ _ runs => runs.conv (fun _ h => h _ rfl) fun _ _ => rfl
    | toArray => exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => toArray_sat mx below ok
    | ofArray => exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => ofArray_sat mx below ok
    | fixedToUint n width =>
      cases width
      exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => fixedToUint_sat mx below ok
    | uintToFixed n width =>
      cases width
      exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => uintToFixed_sat mx below ok
    | abiEncode => exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => abiEncode_sat mx below ok
    | packBE whole => exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => packBE_sat whole mx below ok
    | keccak => exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => keccak_sat mx below ok
    | length =>
      refine un_ok okx fun _ _ x _ _ _ _ mx below ok => length_sat x.length ?_ mx below ok
      rintro M lo heap p ⟨q, eq, low, _, _, word, _⟩
      cases eq
      exact ⟨low, word⟩
    | count =>
      refine un_ok okx fun _ _ xs _ _ _ _ mx below ok => length_sat xs.length ?_ mx below ok
      rintro M lo heap p ⟨q, eq, low, _, _, count, _⟩
      cases eq
      exact ⟨low, by rw [← count, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
    | payload m => exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => payload_sat m mx below ok
    | is m =>
      exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => is_sat m mx below ok
    | inj m =>
      exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => inj_sat m mx below ok
    | ofTuple same =>
      exact un_ok okx fun _ _ _ _ _ _ _ mx below ok => ofTuple_sat same mx below ok
  | bin op rx ry ihx ihy =>
    intro Γ' sub
    have okx := fun Γ'' (sub' : ∀ p ∈ Γ', p ∈ Γ'') =>
      ihx (S := S) Γ'' fun p mem => sub' p (sub p mem)
    have oky := fun Γ'' (sub' : ∀ p ∈ Γ', p ∈ Γ'') =>
      ihy (S := S) Γ'' fun p mem => sub' p (sub p mem)
    cases op with
    | add => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => add_sat mx my below ok)
    | sub => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => sub_sat mx my below ok)
    | mul => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => mul_sat mx my below ok)
    | div => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => div_sat mx my below ok)
    | mod => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => mod_sat mx my below ok)
    | wrapAdd => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => wrapAdd_sat mx my below ok)
    | wrapSub => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => wrapSub_sat mx my below ok)
    | wrapMul => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => wrapMul_sat mx my below ok)
    | bitAnd => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => bitAnd_sat mx my below ok)
    | bitOr => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => bitOr_sat mx my below ok)
    | bitXor => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => bitXor_sat mx my below ok)
    | shl => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => shl_sat mx my below ok)
    | shr => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => shr_sat mx my below ok)
    | lt => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => lt_sat mx my below ok)
    | le => exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => le_sat mx my below ok)
    | signed sop =>
      exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my below ok =>
        signed_sat sop mx my below ok)
    | eq =>
      exact bin_ok okx oky _ (fun _ _ => rfl) fun _ _ _ _ _ _ _ _ _ mx my below ok =>
        equality_sat mx my below ok
    | item =>
      refine bin_ok okx oky _ (fun _ _ => rfl) ?_
      intro Γ'' g xs j ps indices use P K mp mi below ok
      refine Sat.bind (oneWord_sat fun p hp => Sat.bind (oneWord_sat fun i hi => ?_))
      subst hp hi
      exact item_sat mp mi below ok
    | index =>
      refine bin_ok okx oky _ (fun _ _ => rfl) ?_
      intro Γ'' g u w xs ys use P K mx my below ok
      refine Sat.bind (oneWord_sat fun i hi => ?_)
      subst hi
      exact index_sat mx my below ok
    | wide wop =>
      exact bin_ok okx oky _ (fun _ _ => rfl) fun _ _ _ _ _ _ _ _ _ mx my below ok =>
        wide_sat S wop mx my below ok
    | snoc =>
      refine bin_ok okx oky _ (fun _ _ => rfl) ?_
      intro Γ'' g xs x ps ws use P K mp mx below ok
      refine Sat.bind (oneWord_sat fun p hp => ?_)
      subst hp
      exact snoc_sat mp mx below ok
    | chunk =>
      exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => chunk_sat mx my below ok)
    | concat =>
      exact bin_ok okx oky _ (fun _ _ => rfl) (operands_sat fun _ _ _ _ _ _ _ _ _ mx my
        below ok => concat_sat mx my below ok)
  | cons _ _ ihx ihy =>
    intro Γ' sub
    exact cons_ok (fun Γ'' sub' => ihx (S := S) Γ'' fun p mem => sub' p (sub p mem))
      (fun Γ'' sub' => ihy (S := S) Γ'' fun p mem => sub' p (sub p mem))
  | get m _ ih =>
    intro Γ' sub
    exact get_ok m (ih (S := S) Γ' sub)
  | set m _ _ ihx ihy =>
    intro Γ' sub
    exact set_ok m (fun Γ'' sub' => ihx (S := S) Γ'' fun p mem => sub' p (sub p mem))
      (fun Γ'' sub' => ihy (S := S) Γ'' fun p mem => sub' p (sub p mem))
  | update _ _ _ ihv ihi ihx =>
    intro Γ' sub
    exact update_ok (fun Γ'' sub' => ihv (S := S) Γ'' fun p mem => sub' p (sub p mem))
      (fun Γ'' sub' => ihi (S := S) Γ'' fun p mem => sub' p (sub p mem))
      (fun Γ'' sub' => ihx (S := S) Γ'' fun p mem => sub' p (sub p mem))
  | and _ ry ihx ihy =>
    intro Γ' sub
    exact and_ok (fun Γ'' sub' => ihx Γ'' fun p mem => sub' p (sub p mem))
      (fun S' Γ'' sub' => ihy (S := S') Γ'' fun p mem => sub' p (sub p mem))
      (ry.eval_total S.ctx)
  | or _ ry ihx ihy =>
    intro Γ' sub
    exact or_ok (fun Γ'' sub' => ihx Γ'' fun p mem => sub' p (sub p mem))
      (fun S' Γ'' sub' => ihy (S := S') Γ'' fun p mem => sub' p (sub p mem))
      (ry.eval_total S.ctx)
  | ite _ _ _ ihc iht ihe =>
    intro Γ' sub
    exact choose_ok (fun Γ'' sub' => ihc Γ'' fun p mem => sub' p (sub p mem))
      (fun S' Γ'' sub' => iht (S := S') Γ'' fun p mem => sub' p (sub p mem))
      (fun S' Γ'' sub' => ihe (S := S') Γ'' fun p mem => sub' p (sub p mem))
      "a condition" rfl (fun _ _ => rfl)

end Setting

end Omegyu.Compile.Sim
