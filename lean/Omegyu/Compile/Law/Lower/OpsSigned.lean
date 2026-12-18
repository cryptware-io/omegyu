import Omegyu.Compile.Law.Lower.OpsLands
import Omegyu.Compile.Law.Signed

/-!
# Signed arithmetic and conversions between integers

The code `binOp` and `unOp` make of an operation on a signed integer, a
negation, a complement or a conversion between integer types runs as the
source's operation (`Signed.binOp_lands` and the laws beside it, through
`lands_sat`).  The code only grows the state of lowering (`*_tame`): it
names fresh variables and gives the continuation words that read
variables named by then.

Mutation the proofs reject, on 2026-12-13, made to a copy of
`Signed.neg` and `unOp` with the proofs' text unchanged (the copy unchanged
passes):

| Change | Rejected by |
|---|---|
| a negation computes `1 - x` (`lit 1` for `lit 0`) | `neg_sat`, at `Signed.neg_lands` |

The rejection is the law's: `neg_sat` transfers `Signed.neg_lands`, which
is stated for `Signed.neg` itself.
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- The leaves of an integer are its words. -/
theorem Integer.leaves {τ : Ty} (t : Integer τ) (M : Ir.Memory) (lo heap : Nat) (v : τ.denote)
    (ws : List U256) : Leaves M lo heap τ v ws ↔ ws = τ.encode v := by
  cases t <;> exact Iff.rfl

namespace Signed

open Compile.Signed

theorem ranged_tame {g : Lowering} {n : Nat} {r : Ir.Expr} (reads : Wide.Reads g.nextVar r)
    {use : Ir.Expr → LowerM Ir.Code} (tame : Tame₁ g use) :
    Sat (Compile.Signed.ranged n r use) g fun _ _ => True :=
  named_tame reads fun e g₁ le₁ re => Sat.then (tame e g₁ le₁ re)

/-- A fresh variable bound and given on, after code that grows the state. -/
theorem fresh_tame {g : Lowering} {use : Ir.Expr → LowerM Ir.Code} (tame : Tame₁ g use)
    {f : Ir.Var → Ir.Code → Ir.Code} :
    Sat (do let v ← freshVar; return f v (← use (.var v))) g fun _ _ => True :=
  Sat.bind (Sat.freshVar' (Sat.then (tame _ _ (le_fresh g) (Wide.Reads.var (Nat.lt_succ_self _)))))

theorem binOp_tame {n : Fin 257} {β γ : Ty} (op : SignedOp n β γ) {x y : Ir.Expr}
    {g : Lowering} (rx : Wide.Reads g.nextVar x) (ry : Wide.Reads g.nextVar y)
    {use : Ir.Expr → LowerM Ir.Code} (tame : Tame₁ g use) :
    Sat (Compile.Signed.binOp op x y use) g fun _ _ => True := by
  have both : ∀ o, Wide.Reads g.nextVar (.bin o x y) := fun _ => Wide.Reads.bin.2 ⟨rx, ry⟩
  have swap : ∀ o, Wide.Reads g.nextVar (.bin o y x) := fun _ => Wide.Reads.bin.2 ⟨ry, rx⟩
  have pair : ∀ {k : Ir.Expr → Ir.Expr → LowerM Ir.Code},
      (∀ x' y' g₁, g.Le g₁ → Sat (k x' y') g₁ fun _ _ => True) →
      Sat (named x fun x => named y fun y => k x y) g fun _ _ => True :=
    fun each => named_tame rx fun x' g₁ le₁ _ =>
      named_tame (ry.mono le₁.vars) fun y' g₂ le₂ _ => each x' y' g₂ (le₁.trans le₂)
  cases op <;> simp only [Compile.Signed.binOp]
  · split
    · exact ranged_tame (both _) tame
    · exact pair fun _ _ g₁ le => fresh_tame (tame.mono le)
  · split
    · exact ranged_tame (both _) tame
    · exact pair fun _ _ g₁ le => fresh_tame (tame.mono le)
  · split
    · exact ranged_tame (both _) tame
    · exact pair fun _ _ g₁ le => fresh_tame (tame.mono le)
  · refine named_tame ry fun y' g₁ le₁ ry' => Sat.then ?_
    split
    · exact ranged_tame (Wide.Reads.bin.2 ⟨rx.mono le₁.vars, ry'⟩) (tame.mono le₁)
    · exact named_tame (rx.mono le₁.vars) fun x' g₂ le₂ rx' =>
        Sat.then (tame _ g₂ (le₁.trans le₂) (Wide.Reads.bin.2 ⟨rx', ry'.mono le₂.vars⟩))
  · exact named_tame ry fun y' g₁ le₁ ry' =>
      Sat.then (tame _ g₁ le₁ (Wide.Reads.bin.2 ⟨rx.mono le₁.vars, ry'⟩))
  all_goals first
    | exact tame _ g (.refl g) (signExtended_reads (both _))
    | exact tame _ g (.refl g) (signExtended_reads (swap _))
    | exact tame _ g (.refl g) (both _)
    | exact tame _ g (.refl g) (swap _)
    | exact tame _ g (.refl g) (Wide.Reads.un.2 (both _))

theorem neg_tame {n : Nat} {x : Ir.Expr} {g : Lowering} (rx : Wide.Reads g.nextVar x)
    {use : Ir.Expr → LowerM Ir.Code} (tame : Tame₁ g use) :
    Sat (Compile.Signed.neg n x use) g fun _ _ => True := by
  unfold Compile.Signed.neg
  split
  · exact tame _ g (.refl g) (Wide.Reads.lit _ _)
  · exact named_tame rx fun x' g₁ le₁ rx' =>
      Sat.then (tame _ g₁ le₁ (Wide.Reads.bin.2 ⟨Wide.Reads.lit _ _, rx'⟩))

theorem one_reads {n : Nat} {e : Ir.Expr} (r : Wide.Reads n e) : Reads n [e] := by
  intro w mem
  rw [List.mem_singleton.mp mem]
  exact r

theorem complement_tame {τ : Ty} (t : Integer τ) {ws : List Ir.Expr} {g : Lowering}
    (reads : ∀ e ∈ ws, Wide.Reads g.nextVar e) {use : Use} (tame : Tame g use) :
    Sat (Compile.Signed.complement t ws use) g fun _ _ => True := by
  cases t <;> simp only [Compile.Signed.complement]
  · exact tame _ g (.refl g) (one_reads (mask_reads (Wide.Reads.un.2 (low_reads reads))))
  · refine tame _ g (.refl g) (one_reads ?_)
    split
    · exact Wide.Reads.lit _ _
    · exact Wide.Reads.un.2 (low_reads reads)
  · refine tame _ g (.refl g) ?_
    intro w mem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    exact Wide.Reads.un.2 (reads e he)

/-- Words that are copies of words that read below a bound, or zeros. -/
theorem replicate_reads {n k : Nat} {e : Ir.Expr} (r : Wide.Reads n e) {ws : List Ir.Expr}
    (rs : Reads n ws) : Reads n (List.replicate k e ++ ws) := by
  intro w mem
  rcases List.mem_append.mp mem with mem | mem
  · rw [(List.mem_replicate.mp mem).2]
    exact r
  · exact rs w mem

theorem cast_tame {α τ : Ty} (s : Integer α) (t : Integer τ) {ws : List Ir.Expr} {g : Lowering}
    (reads : ∀ e ∈ ws, Wide.Reads g.nextVar e) {use : Use} (tame : Tame g use) :
    Sat (Compile.Signed.cast s t ws use) g fun _ _ => True := by
  have low := low_reads reads
  cases s <;> cases t <;> simp only [Compile.Signed.cast]
  · refine tame _ g (.refl g) (one_reads ?_)
    split
    · exact mask_reads low
    · exact low
  · refine tame _ g (.refl g) (one_reads ?_)
    split
    · exact low
    · exact signExtended_reads low
  · exact tame _ g (.refl g) (replicate_reads (Wide.Reads.lit _ _) (one_reads low))
  · exact tame _ g (.refl g) (one_reads (mask_reads low))
  · refine tame _ g (.refl g) (one_reads ?_)
    split
    · exact low
    · exact signExtended_reads low
  · exact named_tame low fun w g₁ le₁ rw =>
      named_tame (Wide.Reads.bin.2 ⟨Wide.Reads.lit _ _, rw⟩) fun sign g₂ le₂ rs =>
        tame _ g₂ (le₁.trans le₂) (replicate_reads rs (one_reads (rw.mono le₂.vars)))
  · exact tame _ g (.refl g) (one_reads (mask_reads low))
  · exact tame _ g (.refl g) (one_reads (signExtended_reads low))
  · refine tame _ g (.refl g) ?_
    split
    · exact replicate_reads (Wide.Reads.lit _ _) reads
    · exact fun w mem => reads w (List.mem_of_mem_drop mem)

theorem fit_tame {α τ : Ty} (s : Integer α) (t : Integer τ) {ws : List Ir.Expr} {g : Lowering}
    (reads : ∀ e ∈ ws, Wide.Reads g.nextVar e) {use : Use} (tame : Tame g use) :
    Sat (Compile.Signed.fit s t ws use) g fun _ _ => True := by
  unfold Compile.Signed.fit
  refine namedAll_tame ws reads fun ws' g₁ le₁ rws => ?_
  have low : Wide.Reads g₁.nextVar (low ws') := low_reads rws
  cases s <;> cases t <;> simp only <;> (repeat' split) <;> first
    | exact tame _ g₁ le₁ (one_reads low)
    | exact Sat.then (tame _ g₁ le₁ (one_reads low))
    | exact tame _ g₁ le₁ (replicate_reads (Wide.Reads.lit _ _) (one_reads low))
    | exact Sat.then (tame _ g₁ le₁ (replicate_reads (Wide.Reads.lit _ _) (one_reads low)))
    | exact tame _ g₁ le₁ (replicate_reads (Wide.Reads.lit _ _) rws)
    | exact Sat.then (tame _ g₁ le₁ (replicate_reads (Wide.Reads.lit _ _) rws))
    | exact tame _ g₁ le₁ fun w mem => rws w (List.mem_of_mem_drop mem)
    | exact Sat.then (tame _ g₁ le₁ fun w mem => rws w (List.mem_of_mem_drop mem))

end Signed

namespace Setting

variable {S : Setting}

/-- The operations on signed integers. -/
theorem signed_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {n : Fin 257} {β γ : Ty}
    (op : SignedOp n β γ) {a : (Ty.int n).denote} {b : β.denote} {x y : Ir.Expr}
    (mx : ⟨.int n, a, [x]⟩ ∈ Γ) (my : ⟨β, b, [y]⟩ ∈ Γ) (below : Below Γ g.nextVar)
    {use : Use} {P : γ.denote → State → Prop}
    {K : γ.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (binOp (.signed op) x y fun r => use [r]) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (BinOp.signed op).eval a b = .ok v → P v st)
        fun st => ((BinOp.signed op).eval a b).bind (K · st) := by
  have out : ∀ M lo heap (v : γ.denote) ws, Leaves M lo heap γ v ws ↔ ws = γ.encode v := by
    cases op <;> exact fun _ _ _ _ _ => Iff.rfl
  have operand : ∀ M lo heap (v : β.denote) ws, Leaves M lo heap β v ws ↔ ws = β.encode v := by
    cases op <;> exact fun _ _ _ _ _ => Iff.rfl
  have rx : Wide.Reads g.nextVar x := below _ mx x List.mem_cons_self
  have ry : Wide.Reads g.nextVar y := below _ my y List.mem_cons_self
  exact lands_sat out ok below (u := fun r => use [r]) (leaves := fun r => [r]) (fun _ => rfl)
    (Signed.binOp_tame op rx ry ok.tame.one) fun _ _ built s m env =>
      Signed.binOp_lands op a b built rx ry S.c s m (env _ mx)
        ((operand _ _ _ _ _).mp (env _ my))

theorem neg_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {n : Fin 257}
    {u : (Ty.int n).denote} {xs : List Ir.Expr} (mx : ⟨.int n, u, xs⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {use : Use} {P : (Ty.int n).denote → State → Prop}
    {K : (Ty.int n).denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (unOp (.neg (n := n)) xs use) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (UnOp.neg (n := n)).eval u = .ok v → P v st)
        fun st => ((UnOp.neg (n := n)).eval u).bind (K · st) := by
  simp only [unOp]
  refine Sat.bind (oneWord_sat fun x hx => ?_)
  subst hx
  have rx : Wide.Reads g.nextVar x := below _ mx x List.mem_cons_self
  exact lands_sat (fun _ _ _ _ _ => Iff.rfl) ok below (u := fun r => use [r])
    (leaves := fun r => [r]) (fun _ => rfl) (Signed.neg_tame rx ok.tame.one)
    fun _ _ built s m env => Signed.neg_lands u built rx S.c s m (env _ mx)

theorem complement_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {τ : Ty} (t : Integer τ)
    {u : τ.denote} {xs : List Ir.Expr} (mx : ⟨τ, u, xs⟩ ∈ Γ) (below : Below Γ g.nextVar)
    {use : Use} {P : τ.denote → State → Prop}
    {K : τ.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (unOp (.complement t) xs use) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (UnOp.complement t).eval u = .ok v → P v st)
        fun st => ((UnOp.complement t).eval u).bind (K · st) :=
  lands_sat (Integer.leaves t) ok below (u := use) (leaves := id) (fun _ => rfl)
    (Signed.complement_tame t (below _ mx) ok.tame) fun _ _ built s m env =>
      Signed.complement_lands t u built (below _ mx) S.c s m
        ((Integer.leaves t _ _ _ _ _).mp (env _ mx))

theorem cast_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {α τ : Ty} (s : Integer α)
    (t : Integer τ) {u : α.denote} {xs : List Ir.Expr} (mx : ⟨α, u, xs⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {use : Use} {P : τ.denote → State → Prop}
    {K : τ.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (unOp (.cast s t) xs use) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (UnOp.cast s t).eval u = .ok v → P v st)
        fun st => ((UnOp.cast s t).eval u).bind (K · st) :=
  lands_sat (Integer.leaves t) ok below (u := use) (leaves := id) (fun _ => rfl)
    (Signed.cast_tame s t (below _ mx) ok.tame) fun _ _ built sc m env =>
      Signed.cast_lands s t u built (below _ mx) S.c sc m
        ((Integer.leaves s _ _ _ _ _).mp (env _ mx))

theorem fit_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {α τ : Ty} (s : Integer α)
    (t : Integer τ) {u : α.denote} {xs : List Ir.Expr} (mx : ⟨α, u, xs⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {use : Use} {P : τ.denote → State → Prop}
    {K : τ.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (unOp (.fit s t) xs use) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (UnOp.fit s t).eval u = .ok v → P v st)
        fun st => ((UnOp.fit s t).eval u).bind (K · st) :=
  lands_sat (Integer.leaves t) ok below (u := use) (leaves := id) (fun _ => rfl)
    (Signed.fit_tame s t (below _ mx) ok.tame) fun _ _ built sc m env =>
      Signed.fit_lands s t u built (below _ mx) S.c sc m
        ((Integer.leaves s _ _ _ _ _).mp (env _ mx))

end Setting

end Omegyu.Compile.Sim
