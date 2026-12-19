import Omegyu.Logic.Simp

/-!
# Laws of sums of values

A value of a sum is a value of one alternative, `Member.inj`.  Its index is
the alternative's (`index_inj`), and where its words keep that alternative
they keep the value (`get_spread_inj`).

`Expr.cases` names the sum once, then compares it with each alternative in
order, but the last, and runs the arm of the first it holds on the value it
holds: `cases_run`.  The arms are all the code it runs, so it writes no root
that no arm and nothing after it writes (`cases_avoids`), and is read-only
when they all are (`cases_readOnly`).

Mutations the proofs reject, each made and undone on 2026-12-13 as a
well-typed change:

| Change | Rejected by |
|---|---|
| `Arms.dispatch` asks whether the sum holds the next alternative | `cases_run` |
| `Arms.dispatch` runs the first arm on every path | `cases_run`, `cases_avoids`, `cases_readOnly` |
| `UnOp.eval` of `payload` gives the alternative's zero | `cases_run` |
| `UnOp.eval` of `is` compares with the index plus one | `cases_run` |
| `Member.inj` of the first of several holds the second's zero | `index_inj`, `get_spread_inj` |
-/

namespace Omegyu

namespace Member

/-- A value of an alternative has the alternative's index. -/
@[simp] theorem index_inj : {τs : List Ty} → {τ : Ty} → (m : Member τs τ) → (v : τ.denote) →
    Choice.index τs (m.inj v) = m.index
  | [_], _, .here, _ | _ :: _ :: _, _, .here, _ => rfl
  | _ :: σ :: τs, _, .there m, v => by
    simp only [inj, Choice.index, index, index_inj (τs := σ :: τs) m v]
  | [_], _, .there m, _ => nomatch m

/-- Where a sum's words keep the alternative it holds, they keep the value
it holds. -/
@[simp] theorem get_spread_inj : {τs : List Ty} → {τ : Ty} → (m : Member τs τ) →
    (v : τ.denote) → Values.get m (Choice.spread τs (m.inj v)) = v
  | [_], _, .here, _ | _ :: _ :: _, _, .here, _ => rfl
  | _ :: σ :: τs, _, .there m, v => get_spread_inj (τs := σ :: τs) m v
  | [_], _, .there m, _ => nomatch m

end Member

attribute [evm_simp] Member.index_inj Member.get_spread_inj

variable {ι : Operand} {τs : List Ty} {ns : List String} {l : String} {ρ σ : Ty} {c : Context}
  {s : State}

/-- The comparisons from `rest` on, which `place` finds `k` alternatives
into the sum, run the arm of the alternative the sum holds. -/
private theorem dispatch_run (k : Nat) :
    {rest : List Ty} → (place : ∀ {a : Ty}, Member rest a → Member τs a) →
      (∀ {a : Ty} (m : Member rest a), (place m).index = m.index + k) →
      (fs : Arms Ty.denote ι ρ rest) → {τ : Ty} → (m : Member rest τ) → (v : τ.denote) →
      (Arms.dispatch (ns := ns) (l := l) (.var ((place m).inj v)) rest place fs).run c s
        = (fs.get m (.var v)).toStmt.run c s
  | [_], place, _, (f, ()), _, .here, v => by
    simp only [Arms.dispatch, Arms.run, Stmt.run, Expr.eval, UnOp.eval,
      Member.get_spread_inj, pure_bind]
    rfl
  | _ :: _ :: _, place, _, (f, fs), _, .here, v => by
    simp only [Arms.dispatch, Arms.run, Arms.get, Stmt.run, Expr.eval, UnOp.eval,
      Member.index_inj, decide_true, Member.get_spread_inj, pure_bind, ↓reduceIte]
  | _ :: _ :: _, place, at_, (f, fs), _, .there m, v => by
    have miss : (place (.there m)).index ≠ (place .here).index := by
      rw [at_, at_]
      simp only [Member.index]
      omega
    have later := dispatch_run (k + 1) (fun m => place (.there m))
      (fun m => by rw [at_]; simp only [Member.index]; omega) fs m v
    simp only [Arms.dispatch, Stmt.run, Expr.eval, UnOp.eval, Member.index_inj, miss,
      decide_false, pure_bind, Bool.false_eq_true, ↓reduceIte, Arms.get]
    exact later
  | [_], _, _, _, _, .there m, _ => nomatch m

/-- A case analysis of a sum that holds an alternative runs that
alternative's arm on the value it holds, and what follows on what the arm
computes. -/
theorem cases_run {e : Expr Ty.denote (.sum τs ns l)} {arms : Arms Ty.denote ι ρ τs} {τ : Ty}
    (m : Member τs τ) (v : τ.denote) (holds : e.eval c = .ok (m.inj v))
    (k : Expr Ty.denote ρ → Stmt Ty.denote ι σ) :
    (e.cases arms σ k).run c s = (Code.stmt (arms.get m (.var v)).toStmt σ k).run c s := by
  simp only [Expr.cases, Code.stmt, evm_simp, holds]
  rw [dispatch_run 0 (fun m => m) (fun _ => rfl) arms m v]
  rfl

/-! ## What a case analysis may write -/

section Effects

variable {region : Region} {name : String}

private theorem dispatch_avoids {x : Expr Ty.denote (.sum τs ns l)} :
    (rest : List Ty) → (place : ∀ {a : Ty}, Member rest a → Member τs a) →
      (fs : Arms Ty.denote ι ρ rest) →
      (∀ {a : Ty} (m : Member rest a) v, (fs.get m (.var v)).toStmt.Avoids region name) →
      (Arms.dispatch x rest place fs).Avoids region name
  | [], _, (), _ => .panic _
  | [_], _, (_, ()), each => .bind (.ret _) fun v => each .here v
  | _ :: _ :: as, place, (_, fs), each =>
    .ite (.bind (.ret _) fun v => each .here v)
      (dispatch_avoids (_ :: as) (fun m => place (.there m)) fs fun m v => each (.there m) v)

/-- A case analysis writes no place of a root that no arm writes and that
what follows does not write. -/
theorem cases_avoids (e : Expr Ty.denote (.sum τs ns l)) {arms : Arms Ty.denote ι ρ τs}
    (each : ∀ {a : Ty} (m : Member τs a) v, (arms.get m (.var v)).toStmt.Avoids region name)
    {k : Expr Ty.denote ρ → Stmt Ty.denote ι σ} (rest : ∀ x, (k x).Avoids region name) :
    (e.cases arms σ k).Avoids region name :=
  .bind (.ret _) fun _ => .bind (dispatch_avoids τs _ arms each) fun _ => rest _

private theorem dispatch_readOnly {x : Expr Ty.denote (.sum τs ns l)} :
    (rest : List Ty) → (place : ∀ {a : Ty}, Member rest a → Member τs a) →
      (fs : Arms Ty.denote ι ρ rest) →
      (∀ {a : Ty} (m : Member rest a) v, (fs.get m (.var v)).toStmt.ReadOnly) →
      (Arms.dispatch x rest place fs).ReadOnly
  | [], _, (), _ => .panic _
  | [_], _, (_, ()), each => .bind (.ret _) fun v => each .here v
  | _ :: _ :: as, place, (_, fs), each =>
    .ite (.bind (.ret _) fun v => each .here v)
      (dispatch_readOnly (_ :: as) (fun m => place (.there m)) fs fun m v => each (.there m) v)

/-- A case analysis whose arms and continuation are read-only is. -/
theorem cases_readOnly (e : Expr Ty.denote (.sum τs ns l)) {arms : Arms Ty.denote ι ρ τs}
    (each : ∀ {a : Ty} (m : Member τs a) v, (arms.get m (.var v)).toStmt.ReadOnly)
    {k : Expr Ty.denote ρ → Stmt Ty.denote ι σ} (rest : ∀ x, (k x).ReadOnly) :
    (e.cases arms σ k).ReadOnly :=
  .bind (.ret _) fun _ => .bind (dispatch_readOnly τs _ arms each) fun _ => rest _

end Effects

end Omegyu
