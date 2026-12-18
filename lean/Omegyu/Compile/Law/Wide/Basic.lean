import Omegyu.Compile.Lower.Wide
import Omegyu.Ir.Law.Free

/-!
# What the laws of lowered arithmetic are stated and proved with

Lowering arithmetic builds code in continuation style: each piece is given
what uses its result (`Use`) and names its intermediate words with fresh
variables.  Its law says what the built code does when it runs, in terms
of the meaning of intermediate code alone (`Ir.Code.run`, `Ir.Expr.eval`):

* `Continues`: the code runs as the code that `use` built for leaves whose
  values satisfy a predicate, in the variables of the start but for fresh
  ones, and on the same machine.
* `Lands`: the code panics where the meaning of the source operation fails
  with Solidity's panic, and otherwise continues with the words of the
  result (`Ty.encode`).

A law takes the operands' expressions as reading only variables named
before (`Reads`), and gives the same of the leaves it passes on, so the
variables named while building cannot be confused with theirs.

Straight-line pieces are built in `Build`, a state of bindings: `Ran` is a
run of such a piece, `Grew` says it only bound fresh variables, and `Means`
gives the value an expression has after the bindings.
-/

namespace Omegyu.Compile.Wide

/-! ## Variables -/

/-- An expression reads only variables below `n`. -/
def Reads (n : Nat) (e : Ir.Expr) : Prop := ∀ v ∈ e.free, v < n

theorem Reads.mono {n n' : Nat} {e : Ir.Expr} (h : Reads n e) (le : n ≤ n') : Reads n' e :=
  fun v hv => Nat.lt_of_lt_of_le (h v hv) le

theorem Reads.lit (n : Nat) (w : U256) : Reads n (.lit w) := fun _ h => nomatch h

theorem Reads.var {n v : Nat} (h : v < n) : Reads n (.var v) := by
  intro u hu
  simp only [Ir.Expr.free, List.mem_singleton] at hu
  exact hu ▸ h

theorem Reads.un {n : Nat} {op : Ir.Op1} {x : Ir.Expr} : Reads n (.un op x) ↔ Reads n x :=
  Iff.rfl

theorem Reads.bin {n : Nat} {op : Ir.Op2} {x y : Ir.Expr} :
    Reads n (.bin op x y) ↔ Reads n x ∧ Reads n y := by
  simp only [Reads, Ir.Expr.free, List.mem_append]
  exact ⟨fun h => ⟨fun v hv => h v (.inl hv), fun v hv => h v (.inr hv)⟩,
    fun h v hv => hv.elim (h.1 v) (h.2 v)⟩

theorem Reads.tern {n : Nat} {op : Ir.Op3} {x y z : Ir.Expr} :
    Reads n (.tern op x y z) ↔ Reads n x ∧ Reads n y ∧ Reads n z := by
  simp only [Reads, Ir.Expr.free, List.mem_append]
  exact ⟨fun h => ⟨fun v hv => h v (.inl (.inl hv)), fun v hv => h v (.inl (.inr hv)),
    fun v hv => h v (.inr hv)⟩, fun h v hv => hv.elim (·.elim (h.1 v) (h.2.1 v)) (h.2.2 v)⟩

/-- An expression has the same value under variables that agree below a
bound it reads under. -/
theorem Reads.eval {n : Nat} {e : Ir.Expr} (h : Reads n e) (c : Ir.Context) {ρ ρ' : Ir.Vars}
    (agree : ∀ v, v < n → ρ' v = ρ v) : e.eval c ρ' = e.eval c ρ :=
  Ir.Expr.eval_congr c e fun v hv => agree v (h v hv)

/-! ## States of lowering -/

/-- A state of lowering grew into another: it named fresh variables and
join points and changed nothing else. -/
def Grows (g g' : Lowering) : Prop :=
  g.nextVar ≤ g'.nextVar ∧ g.nextJoin ≤ g'.nextJoin ∧ g'.slots = g.slots ∧
    g'.scratch = g.scratch

theorem Grows.refl (g : Lowering) : Grows g g := ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩

theorem Grows.trans {g g' g'' : Lowering} (a : Grows g g') (b : Grows g' g'') : Grows g g'' :=
  ⟨Nat.le_trans a.1 b.1, Nat.le_trans a.2.1 b.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

theorem Grows.var (g : Lowering) (n : Nat) : Grows g { g with nextVar := g.nextVar + n } :=
  ⟨Nat.le_add_right _ _, Nat.le_refl _, rfl, rfl⟩

theorem Grows.join (g : Lowering) : Grows g { g with nextJoin := g.nextJoin + 1 } :=
  ⟨Nat.le_refl _, Nat.le_add_right _ _, rfl, rfl⟩

/-! ## Runs of lowering -/

theorem bind_ok {α β : Type} {m : LowerM α} {f : α → LowerM β} {g g'' : Lowering} {b : β}
    (h : (m >>= f).run g = .ok (b, g'')) :
    ∃ a g', m.run g = .ok (a, g') ∧ (f a).run g' = .ok (b, g'') := by
  simp only [StateT.run_bind] at h
  revert h
  cases m.run g with
  | error e => intro h; cases h
  | ok p => intro h; exact ⟨p.1, p.2, rfl, h⟩

theorem pure_ok {α : Type} {a b : α} {g g' : Lowering}
    (h : (pure a : LowerM α).run g = .ok (b, g')) : b = a ∧ g' = g := by
  cases h
  exact ⟨rfl, rfl⟩

theorem freshVar_ok {g g' : Lowering} {v : Ir.Var} (h : freshVar.run g = .ok (v, g')) :
    v = g.nextVar ∧ g' = { g with nextVar := g.nextVar + 1 } := by
  cases h
  exact ⟨rfl, rfl⟩

theorem freshJoin_ok {g g' : Lowering} {j : Ir.Join} (h : freshJoin.run g = .ok (j, g')) :
    j = g.nextJoin ∧ g' = { g with nextJoin := g.nextJoin + 1 } := by
  cases h
  exact ⟨rfl, rfl⟩

theorem freshVars_ok : (n : Nat) → {g g' : Lowering} → {vs : List Ir.Var} →
    (freshVars n).run g = .ok (vs, g') →
    vs = List.range' g.nextVar n ∧ g' = { g with nextVar := g.nextVar + n }
  | 0, g, g', vs, h => by
    cases h
    exact ⟨rfl, rfl⟩
  | n + 1, g, g', vs, h => by
    obtain ⟨v, g₁, hv, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := freshVar_ok hv
    obtain ⟨rest, g₂, hr, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := freshVars_ok n hr
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨by simp [List.range'_succ], ?_⟩
    simp only [Nat.add_assoc, Nat.add_comm 1 n]

/-! ## What code continues with -/

/-- Code built from state `g` to `g'` runs, from scope `s` and machine `m`,
as the code `k` that `use` built from a later state for leaves whose
values satisfy `P`: in variables `ρ` that agree with the scope's below
`g.nextVar`, on the same machine.  The leaves read only variables named
when `use` was called. -/
def Continues {α : Type} (use : α → LowerM Ir.Code) (leaves : α → List Ir.Expr)
    (g g' : Lowering) (code : Ir.Code) (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)
    (P : List U256 → Prop) : Prop :=
  ∃ a g₁ k g₂ ρ, Grows g g₁ ∧ (use a).run g₁ = .ok (k, g₂) ∧ Grows g₂ g' ∧
    (∀ e ∈ leaves a, Reads g₁.nextVar e) ∧ (∀ v, v < g.nextVar → ρ v = s.vars v) ∧
    P ((leaves a).map (·.eval c ρ)) ∧ code.run c s m = k.run c { s with vars := ρ } m

/-- Code panics with a code, or continues as `Continues` says. -/
def Ends {α : Type} (use : α → LowerM Ir.Code) (leaves : α → List Ir.Expr) (g g' : Lowering)
    (code : Ir.Code) (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine) :
    Option Nat → (List U256 → Prop) → Prop
  | some p, _ => code.run c s m = .reverted (Ir.panicData p)
  | none, P => Continues use leaves g g' code c s m P

/-- Code does what an operation means: it panics with the code of the
panic the meaning fails with, and otherwise continues with the words of
the result. -/
def Lands {α : Type} (use : α → LowerM Ir.Code) (leaves : α → List Ir.Expr) (g g' : Lowering)
    (code : Ir.Code) (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine) {τ : Ty} :
    Except Failure τ.denote → Prop
  | .ok r => Continues use leaves g g' code c s m (· = τ.encode r)
  | .error (.panic p) => code.run c s m = .reverted (Ir.panicData p)
  | .error _ => False

theorem Continues.weaken {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {P Q : List U256 → Prop} (h : Continues use leaves g g' code c s m P)
    (imp : ∀ ws, P ws → Q ws) : Continues use leaves g g' code c s m Q := by
  obtain ⟨a, g₁, k, g₂, ρ, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  exact ⟨a, g₁, k, g₂, ρ, h₁, h₂, h₃, h₄, h₅, imp _ h₆, h₇⟩

/-- Code that continues into `use` ends as the code `use` built does. -/
theorem Continues.ends {α β : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {use' : β → LowerM Ir.Code} {leaves' : β → List Ir.Expr} {g g' : Lowering}
    {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine} {P : List U256 → Prop}
    {out : Option Nat} {Q : List U256 → Prop}
    (h : Continues use leaves g g' code c s m P)
    (next : ∀ a g₁ k g₂ ρ, Grows g g₁ → (use a).run g₁ = .ok (k, g₂) → Grows g₂ g' →
      (∀ e ∈ leaves a, Reads g₁.nextVar e) → (∀ v, v < g.nextVar → ρ v = s.vars v) →
      P ((leaves a).map (·.eval c ρ)) → Ends use' leaves' g₁ g₂ k c { s with vars := ρ } m out Q) :
    Ends use' leaves' g g' code c s m out Q := by
  obtain ⟨a, g₁, k, g₂, ρ, grows₁, built, grows₂, reads, agree, holds, runs⟩ := h
  have inner := next a g₁ k g₂ ρ grows₁ built grows₂ reads agree holds
  cases out with
  | some p => exact runs.trans inner
  | none =>
    obtain ⟨b, g₃, k', g₄, ρ', grows₃, built', grows₄, reads', agree', holds', runs'⟩ := inner
    exact ⟨b, g₃, k', g₄, ρ', grows₁.trans grows₃, built', grows₄.trans grows₂, reads',
      fun v hv => (agree' v (Nat.lt_of_lt_of_le hv grows₁.1)).trans (agree v hv), holds',
      runs.trans runs'⟩

/-- Code that continues into `use` continues as the code `use` built does. -/
theorem Continues.chain {α β : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {use' : β → LowerM Ir.Code} {leaves' : β → List Ir.Expr} {g g' : Lowering}
    {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine} {P Q : List U256 → Prop}
    (h : Continues use leaves g g' code c s m P)
    (next : ∀ a g₁ k g₂ ρ, Grows g g₁ → (use a).run g₁ = .ok (k, g₂) → Grows g₂ g' →
      (∀ e ∈ leaves a, Reads g₁.nextVar e) → (∀ v, v < g.nextVar → ρ v = s.vars v) →
      P ((leaves a).map (·.eval c ρ)) →
      Continues use' leaves' g₁ g₂ k c { s with vars := ρ } m Q) :
    Continues use' leaves' g g' code c s m Q :=
  Continues.ends (out := none) h next

/-- Code that runs as code built later in other variables, which agree on
those named before, continues as that code. -/
theorem Continues.under {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g₁ g₂ g' : Lowering} {code k : Ir.Code} {c : Ir.Context} {s : Ir.Scope}
    {m : Ir.Machine} {P : List U256 → Prop} {ρ : Ir.Vars} (grows₁ : Grows g g₁)
    (grows₂ : Grows g₂ g') (agree : ∀ v, v < g.nextVar → ρ v = s.vars v)
    (runs : code.run c s m = k.run c { s with vars := ρ } m)
    (h : Continues use leaves g₁ g₂ k c { s with vars := ρ } m P) :
    Continues use leaves g g' code c s m P := by
  obtain ⟨a, g₃, k', g₄, ρ', gr₁, built, gr₂, reads, agree', holds, runs'⟩ := h
  exact ⟨a, g₃, k', g₄, ρ', grows₁.trans gr₁, built, gr₂.trans grows₂, reads,
    fun v hv => (agree' v (Nat.lt_of_lt_of_le hv grows₁.1)).trans (agree v hv), holds,
    runs.trans runs'⟩

/-- Code that ends with a panic ends with it whatever it continues into. -/
theorem Ends.panic {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {p : Nat} {P : List U256 → Prop} (h : code.run c s m = .reverted (Ir.panicData p)) :
    Ends use leaves g g' code c s m (some p) P := h

/-- Code lands on a result that cannot fail when it continues with it. -/
theorem Lands.of_ok {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {τ : Ty} {r : τ.denote} {res : Except Failure τ.denote}
    (hres : (pure r : Except Failure τ.denote) = res)
    (h : Continues use leaves g g' code c s m (· = τ.encode r)) :
    Lands use leaves g g' code c s m res := by
  subst hres
  exact h

/-- Code that continues ends as `none`. -/
theorem Continues.toEnds {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {P : List U256 → Prop} (h : Continues use leaves g g' code c s m P) :
    Ends use leaves g g' code c s m none P := h

/-- Code that is the code `use` built continues into it at once. -/
theorem Continues.here {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {k : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {P : List U256 → Prop} {a : α} (built : (use a).run g = .ok (k, g'))
    (reads : ∀ e ∈ leaves a, Reads g.nextVar e) (holds : P ((leaves a).map (·.eval c s.vars))) :
    Continues use leaves g g' k c s m P :=
  ⟨a, g, k, g', s.vars, Grows.refl g, built, Grows.refl g', reads, fun _ _ => rfl, holds, rfl⟩

/-- A step of code: the code after a binding of a fresh variable, run with
it bound, continues into `use`. -/
theorem Continues.bound {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {k : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {P : List U256 → Prop} {e : Ir.Expr}
    (h : Continues use leaves { g with nextVar := g.nextVar + 1 } g' k c
      { s with vars := s.vars.set g.nextVar (e.eval c s.vars) } m P) :
    Continues use leaves g g' (.let_ g.nextVar e k) c s m P := by
  obtain ⟨a, g₁, k', g₂, ρ, grows₁, built, grows₂, reads, agree, holds, runs⟩ := h
  refine ⟨a, g₁, k', g₂, ρ, (Grows.var g 1).trans grows₁, built, grows₂, reads, ?_, holds, runs⟩
  intro v hv
  rw [agree v (Nat.lt_succ_of_lt hv)]
  simp only [Ir.Vars.set, Nat.ne_of_lt hv, ite_false]

/-- `named` passes on an expression of the same value. -/
theorem named_continues {e : Ir.Expr} {use : Ir.Expr → LowerM Ir.Code} {g g' : Lowering}
    {code : Ir.Code} (h : (named e use).run g = .ok (code, g')) (reads : Reads g.nextVar e)
    (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine) :
    Continues use (fun x => [x]) g g' code c s m (· = [e.eval c s.vars]) := by
  unfold named at h
  split at h
  · exact Continues.here h (by simpa using reads) rfl
  · obtain ⟨v, g₁, hv, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := freshVar_ok hv
    obtain ⟨k, g₂, hk, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine Continues.bound (Continues.here hk ?_ ?_)
    · simpa using Reads.var (Nat.lt_succ_self _)
    · simp [Ir.Expr.eval, Ir.Vars.set]

/-- A leaf in front of what code continues with. -/
theorem Continues.cons {use : Use} {a : Ir.Expr} {g g' : Lowering} {code : Ir.Code}
    {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine} {ws : List U256}
    (reads : Reads g.nextVar a)
    (h : Continues (fun as => use (a :: as)) id g g' code c s m (· = ws)) :
    Continues use id g g' code c s m (· = a.eval c s.vars :: ws) := by
  obtain ⟨as, g₁, k, g₂, ρ, grows₁, built, grows₂, reads', agree, holds, runs⟩ := h
  refine ⟨a :: as, g₁, k, g₂, ρ, grows₁, built, grows₂, ?_, agree, ?_, runs⟩
  · intro e he
    simp only [id, List.mem_cons] at he
    rcases he with rfl | he
    · exact reads.mono grows₁.1
    · exact reads' e he
  · simp only [id, List.map_cons] at holds ⊢
    rw [holds, reads.eval c agree]

/-- `namedAll` passes on expressions of the same values. -/
theorem namedAll_continues : (es : List Ir.Expr) → {use : Use} → {g g' : Lowering} →
    {code : Ir.Code} → (namedAll es use).run g = .ok (code, g') →
    (∀ e ∈ es, Reads g.nextVar e) → (c : Ir.Context) → (s : Ir.Scope) → (m : Ir.Machine) →
    Continues use id g g' code c s m (· = es.map (·.eval c s.vars))
  | [], use, g, g', code, h, _, c, s, m => Continues.here h (fun _ h => nomatch h) rfl
  | e :: es, use, g, g', code, h, reads, c, s, m => by
    have first := named_continues h (reads e (.head _)) c s m
    refine Continues.chain first ?_
    intro a g₁ k g₂ ρ grows₁ built _ readsA agree holds
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at holds
    have rest := namedAll_continues es built
      (fun e' he' => (reads e' (.tail _ he')).mono grows₁.1) c { s with vars := ρ } m
    have same : es.map (·.eval c ρ) = es.map (·.eval c s.vars) :=
      List.map_congr_left fun e' he' => (reads e' (.tail _ he')).eval c agree
    rw [same] at rest
    have := Continues.cons (readsA a (.head _)) rest
    simp only [List.map_cons]
    rwa [holds] at this

/-! ## Code under construction -/

/-- Bindings made so far by code under construction. -/
abbrev Bindings := Array (Ir.Var × Ir.Expr)

/-- The variables after bindings, run in order from `ρ`. -/
def after (c : Ir.Context) (ρ : Ir.Vars) (bs : Bindings) : Ir.Vars :=
  bs.toList.foldl (fun ρ b => ρ.set b.1 (b.2.eval c ρ)) ρ

/-- A run of code under construction: from bindings `bs` and state `g`, the
value `a`, bindings `bs'` and state `g'`. -/
def Ran {α : Type} (m : Build α) (bs : Bindings) (g : Lowering) (a : α) (bs' : Bindings)
    (g' : Lowering) : Prop :=
  (m.run bs).run g = .ok ((a, bs'), g')

/-- Code under construction only bound fresh variables. -/
def Grew (bs : Bindings) (g : Lowering) (bs' : Bindings) (g' : Lowering) : Prop :=
  g.nextVar ≤ g'.nextVar ∧ g' = { g with nextVar := g'.nextVar } ∧
    ∃ new : List (Ir.Var × Ir.Expr), bs'.toList = bs.toList ++ new ∧ ∀ b ∈ new, g.nextVar ≤ b.1

/-- An expression of code under construction reads only variables named so
far and has a value after the bindings. -/
def Means (c : Ir.Context) (ρ : Ir.Vars) (bs : Bindings) (g : Lowering) (e : Ir.Expr)
    (w : U256) : Prop :=
  Reads g.nextVar e ∧ e.eval c (after c ρ bs) = w

/-- `Means` for expressions and words in turn. -/
def MeansAll (c : Ir.Context) (ρ : Ir.Vars) (bs : Bindings) (g : Lowering) (es : List Ir.Expr)
    (ws : List U256) : Prop :=
  (∀ e ∈ es, Reads g.nextVar e) ∧ es.map (·.eval c (after c ρ bs)) = ws

theorem Ran.bind {α β : Type} {m : Build α} {f : α → Build β} {bs bs'' : Bindings}
    {g g'' : Lowering} {b : β} (h : Ran (m >>= f) bs g b bs'' g'') :
    ∃ a bs' g', Ran m bs g a bs' g' ∧ Ran (f a) bs' g' b bs'' g'' := by
  unfold Ran at *
  simp only [StateT.run_bind] at h
  revert h
  cases (m.run bs).run g with
  | error e => intro h; cases h
  | ok p => intro h; exact ⟨p.1.1, p.1.2, p.2, rfl, h⟩

theorem Ran.pure {α : Type} {a b : α} {bs bs' : Bindings} {g g' : Lowering}
    (h : Ran (Pure.pure a : Build α) bs g b bs' g') : b = a ∧ bs' = bs ∧ g' = g := by
  unfold Ran at h
  simp only [StateT.run_pure] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

theorem Grew.refl (bs : Bindings) (g : Lowering) : Grew bs g bs g :=
  ⟨Nat.le_refl _, rfl, [], by simp, fun _ h => nomatch h⟩

theorem Grew.trans {bs bs' bs'' : Bindings} {g g' g'' : Lowering} (a : Grew bs g bs' g')
    (b : Grew bs' g' bs'' g'') : Grew bs g bs'' g'' := by
  obtain ⟨le₁, eq₁, new₁, app₁, fresh₁⟩ := a
  obtain ⟨le₂, eq₂, new₂, app₂, fresh₂⟩ := b
  refine ⟨Nat.le_trans le₁ le₂, ?_, new₁ ++ new₂, by rw [app₂, app₁, List.append_assoc], ?_⟩
  · rw [eq₂, eq₁]
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact fresh₁ x hx
    · exact Nat.le_trans le₁ (fresh₂ x hx)

/-- Code under construction grew into a state of lowering that grew. -/
theorem Grew.grows {bs bs' : Bindings} {g g' : Lowering} (h : Grew bs g bs' g') : Grows g g' := by
  obtain ⟨le, eq, _⟩ := h
  rw [eq]
  exact ⟨le, Nat.le_refl _, rfl, rfl⟩

private theorem foldl_set_below (c : Ir.Context) (n : Nat) :
    (new : List (Ir.Var × Ir.Expr)) → (∀ b ∈ new, n ≤ b.1) → (ρ : Ir.Vars) → ∀ v, v < n →
      new.foldl (fun ρ b => ρ.set b.1 (b.2.eval c ρ)) ρ v = ρ v
  | [], _, _, _, _ => rfl
  | b :: new, fresh, ρ, v, hv => by
    simp only [List.foldl_cons]
    rw [foldl_set_below c n new (fun x hx => fresh x (.tail _ hx)) _ v hv]
    simp only [Ir.Vars.set]
    rw [ite_eq_right_iff.2 fun h => absurd h
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv (fresh b (.head _))))]

/-- Bindings that grew keep the variables named before. -/
theorem Grew.after {bs bs' : Bindings} {g g' : Lowering} (h : Grew bs g bs' g') (c : Ir.Context)
    (ρ : Ir.Vars) : ∀ v, v < g.nextVar → Wide.after c ρ bs' v = Wide.after c ρ bs v := by
  obtain ⟨_, _, new, app, fresh⟩ := h
  intro v hv
  simp only [Wide.after, app, List.foldl_append]
  exact foldl_set_below c g.nextVar new fresh _ v hv

theorem Means.grow {c : Ir.Context} {ρ : Ir.Vars} {bs bs' : Bindings} {g g' : Lowering}
    {e : Ir.Expr} {w : U256} (h : Means c ρ bs g e w) (grew : Grew bs g bs' g') :
    Means c ρ bs' g' e w :=
  ⟨h.1.mono grew.1, (h.1.eval c (grew.after c ρ)).trans h.2⟩

theorem MeansAll.grow {c : Ir.Context} {ρ : Ir.Vars} {bs bs' : Bindings} {g g' : Lowering}
    {es : List Ir.Expr} {ws : List U256} (h : MeansAll c ρ bs g es ws)
    (grew : Grew bs g bs' g') : MeansAll c ρ bs' g' es ws :=
  ⟨fun e he => (h.1 e he).mono grew.1,
    (List.map_congr_left fun e he => (h.1 e he).eval c (grew.after c ρ)).trans h.2⟩

theorem MeansAll.nil (c : Ir.Context) (ρ : Ir.Vars) (bs : Bindings) (g : Lowering) :
    MeansAll c ρ bs g [] [] :=
  ⟨fun _ h => (nomatch h), rfl⟩

theorem MeansAll.cons {c : Ir.Context} {ρ : Ir.Vars} {bs : Bindings} {g : Lowering}
    {e : Ir.Expr} {es : List Ir.Expr} {w : U256} {ws : List U256} :
    MeansAll c ρ bs g (e :: es) (w :: ws) ↔ Means c ρ bs g e w ∧ MeansAll c ρ bs g es ws := by
  simp only [MeansAll, Means, List.mem_cons, forall_eq_or_imp, List.map_cons, List.cons.injEq]
  exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

theorem MeansAll.append {c : Ir.Context} {ρ : Ir.Vars} {bs : Bindings} {g : Lowering}
    {es es' : List Ir.Expr} {ws ws' : List U256} (h : MeansAll c ρ bs g es ws)
    (h' : MeansAll c ρ bs g es' ws') : MeansAll c ρ bs g (es ++ es') (ws ++ ws') :=
  ⟨fun e he => (List.mem_append.1 he).elim (h.1 e) (h'.1 e), by rw [List.map_append, h.2, h'.2]⟩

theorem MeansAll.length {c : Ir.Context} {ρ : Ir.Vars} {bs : Bindings} {g : Lowering}
    {es : List Ir.Expr} {ws : List U256} (h : MeansAll c ρ bs g es ws) : es.length = ws.length := by
  rw [← h.2, List.length_map]

theorem MeansAll.reverse {c : Ir.Context} {ρ : Ir.Vars} {bs : Bindings} {g : Lowering}
    {es : List Ir.Expr} {ws : List U256} (h : MeansAll c ρ bs g es ws) :
    MeansAll c ρ bs g es.reverse ws.reverse :=
  ⟨fun e he => h.1 e (List.mem_reverse.1 he), by rw [List.map_reverse, h.2]⟩

/-- `name` binds a fresh variable to an expression unless it is atomic. -/
theorem Ran.name {e : Ir.Expr} {bs bs' : Bindings} {g g' : Lowering} {a : Ir.Expr}
    (h : Ran (Wide.name e) bs g a bs' g') :
    (atomic e = true ∧ a = e ∧ bs' = bs ∧ g' = g) ∨
      (atomic e = false ∧ a = .var g.nextVar ∧ bs' = bs.push (g.nextVar, e) ∧
        g' = { g with nextVar := g.nextVar + 1 }) := by
  unfold Ran Wide.name at h
  cases hx : atomic e
  · rw [hx] at h; cases h; exact .inr ⟨rfl, rfl, rfl, rfl⟩
  · rw [hx] at h; cases h; exact .inl ⟨rfl, rfl, rfl, rfl⟩

/-- A named expression means what the expression means. -/
theorem name_means {c : Ir.Context} {ρ : Ir.Vars} {e : Ir.Expr} {w : U256} {bs bs' : Bindings}
    {g g' : Lowering} {a : Ir.Expr} (h : Ran (Wide.name e) bs g a bs' g')
    (he : Means c ρ bs g e w) : Grew bs g bs' g' ∧ Means c ρ bs' g' a w := by
  rcases Ran.name h with ⟨_, ha, hb, hg⟩ | ⟨_, ha, hb, hg⟩ <;> rw [ha, hb, hg]
  · exact ⟨Grew.refl bs g, he⟩
  · have grew : Grew bs g (bs.push (g.nextVar, e)) { g with nextVar := g.nextVar + 1 } :=
      ⟨Nat.le_succ _, rfl, [(g.nextVar, e)], by simp, by simp⟩
    refine ⟨grew, Reads.var (Nat.lt_succ_self _), ?_⟩
    simp only [Ir.Expr.eval, Wide.after, Array.toList_push, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Ir.Vars.set, ite_true]
    exact he.2

/-- Expressions named in turn mean what they meant. -/
theorem mapM_name_means {c : Ir.Context} {ρ : Ir.Vars} :
    (es : List Ir.Expr) → {ws : List U256} → {bs bs' : Bindings} → {g g' : Lowering} →
    {as : List Ir.Expr} → Ran (es.mapM Wide.name) bs g as bs' g' →
    MeansAll c ρ bs g es ws → Grew bs g bs' g' ∧ MeansAll c ρ bs' g' as ws
  | [], ws, bs, bs', g, g', as, h, he => by
    simp only [List.mapM_nil] at h
    obtain ⟨ha, hb, hg⟩ := Ran.pure h
    rw [ha, hb, hg]
    exact ⟨Grew.refl bs g, he⟩
  | e :: es, ws, bs, bs', g, g', as, h, he => by
    cases ws with
    | nil => cases he.length
    | cons w ws =>
      rw [MeansAll.cons] at he
      simp only [List.mapM_cons] at h
      obtain ⟨a, bs₁, g₁, ha, h⟩ := Ran.bind h
      obtain ⟨as', bs₂, g₂, has, h⟩ := Ran.bind h
      obtain ⟨rfl, rfl, rfl⟩ := Ran.pure h
      obtain ⟨grew₁, ma⟩ := name_means ha he.1
      obtain ⟨grew₂, mas⟩ := mapM_name_means es has (he.2.grow grew₁)
      exact ⟨grew₁.trans grew₂, MeansAll.cons.2 ⟨ma.grow grew₂, mas⟩⟩

/-- A loop of code under construction keeps an invariant of the index and
its state. -/
theorem Ran.forIn {α β : Type} (xs : List α) (f : α → β → Build (ForInStep β))
    (I : Nat → β → Bindings → Lowering → Prop)
    (step : ∀ i (hi : i < xs.length) b bs g r bs' g', I i b bs g →
      Ran (f xs[i] b) bs g r bs' g' → ∃ b', r = .yield b' ∧ I (i + 1) b' bs' g')
    {init b : β} {bs bs' : Bindings} {g g' : Lowering} (start : I 0 init bs g)
    (h : Ran (ForIn.forIn xs init f) bs g b bs' g') : I xs.length b bs' g' := by
  suffices aux : ∀ (ys : List α) (k : Nat) (b₀ : β) (bs₀ : Bindings) (g₀ : Lowering),
      k ≤ xs.length → xs.drop k = ys → I k b₀ bs₀ g₀ → Ran (ForIn.forIn ys b₀ f) bs₀ g₀ b bs' g' →
      I xs.length b bs' g' from aux xs 0 init bs g (Nat.zero_le _) rfl start h
  intro ys
  induction ys with
  | nil =>
    intro k b₀ bs₀ g₀ le drop inv h
    simp only [List.forIn_nil] at h
    obtain ⟨rfl, rfl, rfl⟩ := Ran.pure h
    have : xs.length ≤ k := List.drop_eq_nil_iff.1 drop
    rwa [Nat.le_antisymm le this] at inv
  | cons y ys ih =>
    intro k b₀ bs₀ g₀ _ drop inv h
    have lt : k < xs.length := by
      apply Nat.lt_of_not_le
      intro ge
      rw [List.drop_eq_nil_iff.2 ge] at drop
      cases drop
    have hy : xs[k] = y := by
      have := congrArg List.head? drop
      rw [List.head?_drop, List.head?_cons, List.getElem?_eq_getElem lt] at this
      exact Option.some.inj this
    simp only [List.forIn_cons] at h
    obtain ⟨r, bs₁, g₁, hr, h⟩ := Ran.bind h
    obtain ⟨b', rfl, inv'⟩ := step k lt b₀ bs₀ g₀ r bs₁ g₁ inv (hy ▸ hr)
    refine ih (k + 1) b' bs₁ g₁ lt ?_ inv' h
    rw [← List.drop_drop, drop, List.drop_one, List.tail_cons]

/-- Code under construction that binds only fresh variables, however it runs. -/
structure Fresh {α : Type} (m : Build α) : Prop where
  grew : ∀ {bs g a bs' g'}, Ran m bs g a bs' g' → Grew bs g bs' g'

theorem Fresh.pure {α : Type} (a : α) : Fresh (Pure.pure a : Build α) := ⟨fun h => by
  obtain ⟨-, rfl, rfl⟩ := Ran.pure h
  exact Grew.refl _ _⟩

theorem Fresh.bind {α β : Type} {m : Build α} {f : α → Build β} (hm : Fresh m)
    (hf : ∀ a, Fresh (f a)) : Fresh (m >>= f) := ⟨fun h => by
  obtain ⟨_, _, _, h₁, h₂⟩ := Ran.bind h
  exact (hm.grew h₁).trans ((hf _).grew h₂)⟩

theorem Fresh.map {α β : Type} {m : Build α} (f : α → β) (hm : Fresh m) : Fresh (f <$> m) := by
  rw [map_eq_pure_bind]
  exact hm.bind fun _ => Fresh.pure _

theorem Fresh.name (e : Ir.Expr) : Fresh (Wide.name e) := ⟨fun {_ g _ _ _} h => by
  rcases Ran.name h with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
  · exact Grew.refl _ _
  · exact ⟨Nat.le_succ _, rfl, [(g.nextVar, e)], by simp, by simp⟩⟩

theorem Fresh.forIn {α β : Type} {f : α → β → Build (ForInStep β)}
    (hf : ∀ x b, Fresh (f x b)) : (xs : List α) → (init : β) → Fresh (ForIn.forIn xs init f)
  | [], init => by
    rw [List.forIn_nil]
    exact Fresh.pure init
  | x :: xs, init => by
    rw [List.forIn_cons]
    refine (hf x init).bind fun step => ?_
    cases step with
    | done b => exact Fresh.pure b
    | yield b => exact Fresh.forIn hf xs b

/-- Closes `Fresh` of code built from `name`, `pure`, binds, maps, branches
and loops, matching each without unfolding it. -/
macro "fresh" : tactic => `(tactic| repeat' (first
  | with_reducible exact Fresh.pure _
  | with_reducible exact Fresh.name _
  | with_reducible refine Fresh.bind ?_ fun _ => ?_
  | with_reducible refine Fresh.map _ ?_
  | with_reducible refine Fresh.forIn (fun _ _ => ?_) _ _
  | split
  | dsimp only))

theorem run_branch (cond : Ir.Expr) (a b : Ir.Code) (c : Ir.Context) (s : Ir.Scope)
    (m : Ir.Machine) :
    (Ir.Code.branch cond a b).run c s m =
      if cond.eval c s.vars ≠ 0 then a.run c s m else b.run c s m := rfl

theorem run_panic (p : Nat) (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine) :
    (Ir.Code.panic p).run c s m = .reverted (Ir.panicData p) := rfl

/-- The code of bindings runs as what follows them, with the bindings made. -/
theorem run_lets (c : Ir.Context) (bs : Bindings) (code : Ir.Code) (s : Ir.Scope)
    (m : Ir.Machine) :
    (bs.foldr (fun (v, e) rest => Ir.Code.let_ v e rest) code).run c s m =
      code.run c { s with vars := after c s.vars bs } m := by
  rw [← Array.foldr_toList]
  unfold after
  generalize bs.toList = l
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldr_cons, List.foldl_cons]
    rw [Ir.Code.run, ih]

/-- Code built by `Build.code` continues into what follows the bindings with
the value the bindings computed. -/
theorem code_continues {α : Type} {mb : Build α} {rest : α → LowerM Ir.Code}
    {leaves : α → List Ir.Expr} {g g' : Lowering} {code : Ir.Code} {c : Ir.Context}
    {s : Ir.Scope} {m : Ir.Machine} {P : List U256 → Prop}
    (h : (Build.code mb rest).run g = .ok (code, g'))
    (spec : ∀ a bs g₁, Ran mb #[] g a bs g₁ → Grew #[] g bs g₁ ∧
      ∃ ws, MeansAll c s.vars bs g₁ (leaves a) ws ∧ P ws) :
    Continues rest leaves g g' code c s m P := by
  unfold Build.code at h
  obtain ⟨⟨a, bs⟩, g₁, hm, h⟩ := bind_ok h
  obtain ⟨k, g₂, hk, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  obtain ⟨grew, ws, means, holds⟩ := spec a bs g₁ hm
  refine ⟨a, g₁, k, g', after c s.vars bs, grew.grows, hk, Grows.refl _, means.1, ?_, ?_, ?_⟩
  · intro v hv
    exact (grew.after c s.vars v hv).trans rfl
  · rw [means.2]
    exact holds
  · exact run_lets c bs k s m

end Omegyu.Compile.Wide
