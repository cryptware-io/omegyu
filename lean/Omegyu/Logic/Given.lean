import Omegyu.Lang.Derive
import Omegyu.Logic.Derive

/-!
# Code where another value is installed

`Stmt.given` moves code to a contract that installs another value: each read
of the installed value becomes a statement that finds it.  `Stmt.run_given`
says what the moved code does: when that statement computes one value and
changes nothing, the code does what it did in a contract with that value
installed.  Code that never reads the installed value asks nothing of the
statement, so it does the same wherever it is.

`Context.withInstalled` is the context of code whose image holds other
words.  Expressions, arguments and paths mean the same there: only the read
of the installed value sees them.

Changes that these proofs reject, each made and undone on 2026-12-19:

| Change | Rejected by |
|---|---|
| `Stmt.given` drops a write to storage | `Stmt.run_given` |
| `Stmt.given` runs a loop zero times | `Stmt.run_given` |
| `Context.withInstalled` keeps the words it had | `Stmt.run_given` |
-/

namespace Omegyu

variable {ι κ : Operand} {τ : Ty}

/-- The context of code whose image holds other installed words. -/
def Context.withInstalled (c : Context) (words : List U256) : Context :=
  { c with immutables := words }

theorem Context.withInstalled_oracle (c : Context) (words : List U256) :
    (c.withInstalled words).oracle = c.oracle := rfl

theorem Context.withInstalled_toEnv (c : Context) (words : List U256) :
    (c.withInstalled words).toEnv = c.toEnv := rfl

theorem EnvVar.eval_withInstalled (v : EnvVar τ) (c : Context) (words : List U256) :
    v.eval (c.withInstalled words) = v.eval c := by
  cases v <;> rfl

/-- An expression means the same whatever is installed: only a statement
reads the installed value. -/
theorem Expr.eval_withInstalled (e : Expr Ty.denote τ) (c : Context) (words : List U256) :
    e.eval (c.withInstalled words) = e.eval c := by
  induction e <;> simp_all [Expr.eval, EnvVar.eval_withInstalled, Context.withInstalled_toEnv]

theorem Args.eval_withInstalled : {τs : List Ty} → (xs : Args Ty.denote τs) → (c : Context) →
    (words : List U256) → xs.eval (c.withInstalled words) = xs.eval c
  | [], _, _, _ => rfl
  | _ :: _, (x, xs), c, words => by
    simp only [Args.eval, Expr.eval_withInstalled, Args.eval_withInstalled xs c words]

theorem Args.values_withInstalled : {τs : List Ty} → (xs : Args Ty.denote τs) →
    (c : Context) → (words : List U256) → xs.values (c.withInstalled words) = xs.values c
  | [], _, _, _ => rfl
  | _ :: _, (x, xs), c, words => by
    show (do
        let v ← x.eval (c.withInstalled words)
        let rest ← Args.values xs (c.withInstalled words)
        pure (v, rest)) = _
    rw [Expr.eval_withInstalled, Args.values_withInstalled xs c words]
    rfl

theorem Args.encoded_withInstalled {τs : List Ty} (xs : Args Ty.denote τs) (c : Context)
    (words : List U256) : xs.encoded (c.withInstalled words) = xs.encoded c := by
  simp only [Args.encoded, Args.eval_withInstalled, Args.values_withInstalled]

theorem Path.eval_withInstalled {top : Shape} : {shape : Shape} →
    (p : Path Ty.denote top shape) → (c : Context) → (words : List U256) →
      p.eval (c.withInstalled words) = p.eval c
  | _, .here, _, _ => rfl
  | _, .key p k, c, words => by
    simp only [Path.eval, Expr.eval_withInstalled, Path.eval_withInstalled p c words]
  | _, .fst p, c, words => by simp only [Path.eval, Path.eval_withInstalled p c words]
  | _, .snd p, c, words => by simp only [Path.eval, Path.eval_withInstalled p c words]
  | _, .count p, c, words => by simp only [Path.eval, Path.eval_withInstalled p c words]
  | _, .item p i, c, words => by
    simp only [Path.eval, Expr.eval_withInstalled, Path.eval_withInstalled p c words]
  | _, .tag p, c, words => by simp only [Path.eval, Path.eval_withInstalled p c words]
  | _, .alt p _, c, words => by simp only [Path.eval, Path.eval_withInstalled p c words]

theorem Ether.eval_withInstalled {m : Mutability} (e : Ether Ty.denote m) (c : Context)
    (words : List U256) : e.eval (c.withInstalled words) = e.eval c := by
  cases e <;> simp only [Ether.eval, Expr.eval_withInstalled]

/-- The statement of a function at some arguments is the same code as the
function at variables that carry nothing. -/
theorem Fn.Related.apply {ts : List Ty} (args : Values ts)
    {a : Fn Ty.denote ι ts τ} {b : Fn Blank ι ts τ} {Γ : Pairs Ty.denote Blank}
    (h : Fn.Related Γ a b) : ∃ Δ, Stmt.Related Δ (Fn.apply a args) (Fn.blank b) := by
  induction ts generalizing Γ with
  | nil => exact ⟨Γ, h⟩
  | cons t ts ih =>
    obtain ⟨x, xs⟩ := args
    exact ih xs (h x ())

/-- The checks of an index along a path run alike on both sides when what
follows them does. -/
private theorem guard_given {top shape : Shape} (r : Region) (name : String)
    (info : StorageInfo top) (p : Path Ty.denote top shape) (k : Stmt Ty.denote κ τ)
    (k' : Stmt Ty.denote ι τ) (c : Context) (words : List U256)
    (same : ∀ s, k.run c s = k'.run (c.withInstalled words) s) :
    ∀ s, (p.protect r name info k).run c s =
      (p.protect r name info k').run (c.withInstalled words) s := by
  induction p generalizing k k' with
  | here => exact same
  | item p i ih =>
    apply ih
    intro s
    simp only [Stmt.run, Path.eval, Path.eval_withInstalled, Expr.eval_withInstalled, same]
  | key _ _ ih | fst _ ih | snd _ ih | count _ ih | tag _ ih | alt _ _ ih => exact ih k k' same

/-- Code moved to a contract that installs another value does what it did
where `words` were installed, when every read of the installed value now
computes the value of those words and changes nothing.  The premise is asked
once for each read the code makes, so code that makes none needs nothing. -/
theorem Stmt.run_given {Γ : Pairs Ty.denote Blank} {st : Stmt Ty.denote ι τ}
    {blank : Stmt Blank ι τ} (rel : Stmt.Related Γ st blank) (read : Stmt Ty.denote κ ι.ty)
    (c : Context) (words : List U256)
    (valid : ∀ _made ∈ Stmt.gather Stmt.imageReads blank, ∀ s,
      read.indexed.run c s = .ok (ι.ty.decode words, s)) :
    ∀ s, (st.given read).indexed.run c s = st.indexed.run (c.withInstalled words) s := by
  induction rel with
  | bind _ _ lhs rhs =>
    have l := lhs (fun t mem => valid t (List.mem_append_left _ mem))
    have r := fun x => rhs x () (fun t mem => valid t (List.mem_append_right _ mem))
    intro s
    simp only [Stmt.given, Stmt.indexed, Stmt.run, l, r]
  | ite _ _ _ lhs rhs =>
    have l := lhs (fun t mem => valid t (List.mem_append_left _ mem))
    have r := rhs (fun t mem => valid t (List.mem_append_right _ mem))
    intro s
    simp only [Stmt.given, Stmt.indexed, Stmt.run, Expr.eval_withInstalled, l, r]
  | loop _ _ _ ih =>
    have step := fun i v => ih i () v () valid
    intro s
    simp only [Stmt.given, Stmt.indexed, Stmt.run, Expr.eval_withInstalled, step]
  | immutable => exact valid _ (.head _)
  | load | store =>
    simp only [Stmt.given, Stmt.indexed, Ref.protect]
    apply guard_given
    intro s
    simp only [Stmt.run, Path.eval_withInstalled, Expr.eval_withInstalled]
  | _ =>
    intro s
    simp only [Stmt.given, Stmt.indexed, Stmt.run, Expr.eval_withInstalled,
      Args.encoded_withInstalled, Ether.eval_withInstalled, Args.values_withInstalled,
      Context.withInstalled_toEnv, Context.withInstalled_oracle] <;> rfl

/-- A method moved to a contract that installs another value answers a call
as it did where `words` were installed, when every read of the installed
value now computes the value of those words and changes nothing. -/
theorem Method.call_given_installed (m : Method ι) (uniform : m.Uniform)
    (read : {V : Ty → Type} → Stmt V κ ι.ty) (quiet : Stmt.ReadOnly (read (V := Ty.denote)))
    (args : Values m.params) (c : Context) (words : List U256)
    (valid : ∀ _made ∈ Stmt.gather Stmt.imageReads (Fn.blank m.body), ∀ s,
      (read (V := Ty.denote)).indexed.run c s = .ok (ι.ty.decode words, s)) (s : State) :
    (m.given read quiet).call args c s = m.call args (c.withInstalled words) s := by
  obtain ⟨_, rel⟩ := Fn.Related.apply args (uniform Ty.denote Blank)
  rw [Method.call_given]
  exact Stmt.run_given rel read c words valid s

end Omegyu
