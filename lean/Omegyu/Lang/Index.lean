import Omegyu.Lang.Related
import Omegyu.Lang.Semantics

/-!
# Live indices for installed handlers

An element handle can outlive the list length observed when it was
obtained. Check each enclosing count, outside in, at the point of use.
This source operation is shared by evaluation and lowering. It uses the
ordinary typed statements and reads only the accessed root.
-/

namespace Omegyu

variable {V W : Ty → Type} {ι : Operand} {top shape : Shape} {τ : Ty}

def Path.protect (r : Region) (name : String) (info : StorageInfo top) :
    {σ : Shape} → Path V top σ → Stmt V ι τ → Stmt V ι τ
  | _, .here, next => next
  | _, .item p i, next =>
    p.protect r name info (.bind (.load ⟨r, name, top, .count p, info⟩) fun n =>
      .ite (.bin .lt i (.var n)) next (.panic 0x32))
  | _, .key p _, next | _, .fst p, next | _, .snd p, next | _, .count p, next
  | _, .tag p, next | _, .alt p _, next => p.protect r name info next

def Ref.protect (p : Ref V shape) (next : Stmt V ι τ) :=
  p.path.protect p.region p.name p.info next

/-- Install access checks under every binder, branch and loop body. -/
def Stmt.indexed : {t : Ty} → Stmt V ι t → Stmt V ι t
  | _, .bind x k => .bind x.indexed fun a => (k a).indexed
  | _, .ite b t e => .ite b t.indexed e.indexed
  | _, .loop n a body => .loop n a fun i v => (body i v).indexed
  | _, .load p => p.protect (.load p)
  | _, .store p v => p.protect (.store p v)
  | _, s => s

/-- A property preserved by a count read followed by a bounds check is
preserved by checking any number of enclosing lists. -/
theorem Path.protect_preserves {P : Stmt V ι τ → Prop} (r : Region) (name : String)
    (info : StorageInfo top) (path : Path V top shape) {next : Stmt V ι τ} (base : P next)
    (step : ∀ {k : Stmt V ι τ} {e : Shape} (p : Path V top (.list e)) (i : Expr V .u256), P k →
      P (.bind (.load ⟨r, name, top, .count p, info⟩) fun n =>
        .ite (.bin .lt i (.var n)) k (.panic 0x32))) :
    P (path.protect r name info next) := by
  induction path generalizing next with
  | here => exact base
  | item p i ih => exact ih (step p i base)
  | key _ _ ih | fst _ ih | snd _ ih | count _ ih | tag _ ih | alt _ _ ih => exact ih base

variable {Γ Δ : Pairs V W}

theorem Expr.Related.extend {x : Expr V τ} {y : Expr W τ}
    (h : Expr.Related Γ x y) (inc : Γ ⊆ Δ) : Expr.Related Δ x y := by
  induction h with
  | var m => exact .var (inc m)
  | _ => constructor <;> assumption

theorem Path.Related.extend {x : Path V top shape} {y : Path W top shape}
    (h : Path.Related Γ x y) (inc : Γ ⊆ Δ) : Path.Related Δ x y := by
  induction h with
  | key _ e ih => exact .key ih (e.extend inc)
  | item _ e ih => exact .item ih (e.extend inc)
  | _ => constructor <;> assumption

theorem Ref.Related.extend {x : Ref V shape} {y : Ref W shape}
    (h : Ref.Related Γ x y) (inc : Γ ⊆ Δ) : Ref.Related Δ x y := by
  cases h with
  | mk r n t h => exact .mk r n t (h.extend inc)

private theorem Path.Related.protect {x : Path V top shape} {y : Path W top shape}
    (h : Path.Related Γ x y) (r : Region) (name : String) (info : StorageInfo top)
    {k : Stmt V ι τ} {l : Stmt W ι τ} (next : ∀ Δ, Γ ⊆ Δ → Stmt.Related Δ k l) :
    Stmt.Related Γ (x.protect r name info k) (y.protect r name info l) := by
  induction h generalizing k l with
  | here => exact next _ (List.Subset.refl _)
  | item p e ih =>
    apply ih
    intro Δ inc
    refine .bind (.load (.mk r name top (.count (p.extend inc)))) (fun a b => ?_)
    have more : Γ ⊆ (⟨.u256, a, b⟩ :: Δ : Pairs V W) := fun _ mem =>
      List.mem_cons_of_mem _ (inc mem)
    exact .ite (.bin .lt (e.extend more) (.var List.mem_cons_self)) (next _ more) (.panic 0x32)
  | key _ _ ih | fst _ ih | snd _ ih | count _ ih | tag _ ih | alt _ _ ih => exact ih next

private theorem Ref.Related.protect {x : Ref V shape} {y : Ref W shape}
    (h : Ref.Related Γ x y) {k : Stmt V ι τ} {l : Stmt W ι τ}
    (next : ∀ Δ, Γ ⊆ Δ → Stmt.Related Δ k l) :
    Stmt.Related Γ (x.protect k) (y.protect l) := by
  cases h with
  | mk r n t h => exact h.protect r n _ next

theorem Stmt.Related.indexed {x : Stmt V ι τ} {y : Stmt W ι τ} (h : Stmt.Related Γ x y) :
    Stmt.Related Γ x.indexed y.indexed := by
  induction h with
  | bind _ _ ih k => exact .bind ih k
  | ite c _ _ a b => exact .ite c a b
  | loop n v _ body => exact .loop n v body
  | load p => exact p.protect fun _ inc => .load (p.extend inc)
  | store p v => exact p.protect fun _ inc => .store (p.extend inc) (v.extend inc)
  | _ => simp only [Stmt.indexed]; constructor <;> assumption

end Omegyu
