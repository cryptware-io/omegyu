import Omegyu.Lang.Contract
import Omegyu.Logic.Result
import Omegyu.Logic.Storage

/-!
# Successful access to list elements

At every index in a path, compare the evaluated index with the count at
that prefix of the path in the current state. In particular, a successful
installed statement has the same value and effects as its original body.
-/

namespace Omegyu

variable {ι : Operand} {top shape : Shape} {τ : Ty} {c : Context} {s : State}

def Path.Live (r : Region) (name : String) (c : Context) (s : State) :
    {σ : Shape} → Path Ty.denote top σ → Prop
  | _, .here => True
  | _, .item p i => p.Live r name c s ∧
      ∃ path j, p.eval c = .ok path ∧ i.eval c = .ok j ∧ j < s.read r name path .u256
  | _, .key p _ | _, .fst p | _, .snd p | _, .count p
  | _, .tag p | _, .alt p _ => p.Live r name c s

theorem Path.protect_ok (r : Region) (name : String) (info : StorageInfo top)
    (p : Path Ty.denote top shape) (k : Stmt Ty.denote ι τ) (out : τ.denote × State) :
    (p.protect r name info k).run c s = .ok out ↔ p.Live r name c s ∧ k.run c s = .ok out := by
  induction p generalizing k with
  | here => simp [protect, Live]
  | key _ _ ih | fst _ ih | snd _ ih | count _ ih | tag _ ih | alt _ _ ih =>
    exact ih k
  | item p i ih =>
    rw [protect, ih, Live, and_assoc]
    apply and_congr_right
    intro _
    cases hp : p.eval c <;> cases hi : i.eval c <;>
      simp [Stmt.run, Path.eval, hp, Expr.eval, hi, BinOp.eval, evm_simp]

theorem Path.Live.run {r : Region} {name : String} {p : Path Ty.denote top shape}
    (live : p.Live r name c s) (info : StorageInfo top) (k : Stmt Ty.denote ι τ) :
    (p.protect r name info k).run c s = k.run c s := by
  induction p generalizing k with
  | here => rfl
  | key _ _ ih | fst _ ih | snd _ ih | count _ ih | tag _ ih | alt _ _ ih => exact ih live k
  | item p i ih =>
    obtain ⟨prior, path, j, hp, hi, lt⟩ := live
    rw [protect, ih prior _]
    simp [Stmt.run, Path.eval, hp, Expr.eval, hi, BinOp.eval, evm_simp, lt]

theorem Path.expired {r : Region} {name : String} {p : Path Ty.denote top (.list shape)}
    (live : p.Live r name c s) (info : StorageInfo top) (k : Stmt Ty.denote ι τ)
    {path : List Step} {i : Expr Ty.denote .u256} {j : U256}
    (head : p.eval c = .ok path) (index : i.eval c = .ok j)
    (past : s.read r name path .u256 ≤ j) :
    ((p.item i).protect r name info k).run c s = .error (.panic 0x32) := by
  rw [protect, live.run]
  have out : ¬j < s.read r name path .u256 := fun h => Nat.not_lt.mpr past h
  simp [Stmt.run, Path.eval, head, Expr.eval, index, BinOp.eval, evm_simp, out]


/-- A write no closer to the root cannot change any of a handle's enclosing counts. -/
theorem Path.Live.write {r : Region} {name : String} {p : Path Ty.denote top shape}
    (live : p.Live r name c s) {path : List Step} (resolved : p.eval c = .ok path)
    (q : Region) (root : String) (steps : List Step) (t : Ty) (x : t.denote)
    (far : path.length ≤ steps.length) : p.Live r name c (s.write q root steps t x) := by
  induction p generalizing path with
  | here => trivial
  | count _ ih | tag _ ih => exact ih live resolved far
  | fst p ih | snd p ih | alt p _ ih =>
    simp only [Path.eval] at resolved
    cases h : p.eval c with
    | error e => rw [h] at resolved; cases resolved
    | ok a =>
      rw [h] at resolved
      cases resolved
      exact ih live h (by simp at far; omega)
  | key p k ih =>
    simp only [Path.eval] at resolved
    cases h : p.eval c <;> cases e : k.eval c <;> rw [h] at resolved
    · cases resolved
    · cases resolved
    · rw [Except.ok_bind, e] at resolved; cases resolved
    rw [Except.ok_bind, e] at resolved
    cases resolved
    exact ih live h (by simp at far; omega)
  | item p i ih =>
    obtain ⟨prior, a, j, hp, hi, lt⟩ := live
    simp only [Path.eval, hp, hi, evm_simp, Except.ok.injEq] at resolved
    subst path
    have longer : a.length < steps.length := by simp at far; omega
    refine ⟨ih prior hp (by omega), a, j, hp, hi, ?_⟩
    rw [State.read_write_of_ne _ _ _ _ _ _ _ _ _ _ (.inr (.inr (by intro h; subst a; omega)))]
    exact lt

private theorem iterate_success {α : Type} {f g : Nat → α → Except Failure α}
    (each : ∀ i a b, f i a = .ok b → g i a = .ok b) :
    ∀ n i a b, iterate f n i a = .ok b → iterate g n i a = .ok b
  | 0, _, _, _, ok => ok
  | n + 1, i, a, b, ok => by
    simp only [iterate] at ok ⊢
    cases first : f i a with
    | error e => rw [first] at ok; cases ok
    | ok v =>
      rw [first, Except.ok_bind] at ok
      rw [each i a v first, Except.ok_bind]
      exact iterate_success each n (i + 1) v b ok

theorem Stmt.indexed_ok (x : Stmt Ty.denote ι τ) {out : τ.denote × State}
    (ok : x.indexed.run c s = .ok out) : x.run c s = .ok out := by
  induction x generalizing s with
  | load r | store r _ => exact ((r.path.protect_ok _ _ _ _ _).mp ok).2
  | bind x k ih next =>
    rw [indexed, run] at ok
    rw [run]
    cases first : x.indexed.run c s with
    | error e => rw [first] at ok; cases ok
    | ok a =>
      rw [first, Except.ok_bind] at ok
      rw [ih first, Except.ok_bind]
      exact next a.1 ok
  | ite b t e yes no =>
    rw [indexed, run] at ok
    rw [run]
    cases hb : b.eval c with
    | error e => rw [hb] at ok; cases ok
    | ok v =>
      rw [hb, Except.ok_bind] at ok
      rw [Except.ok_bind]
      split at ok <;> split <;> first | exact yes ok | exact no ok | contradiction
  | loop n init body ih =>
    rw [indexed, run] at ok
    rw [run]
    cases hn : n.eval c <;> cases hv : init.eval c <;>
      simp only [hn, hv, Except.error_bind, Except.ok_bind] at ok ⊢ <;> try contradiction
    exact iterate_success (fun i a b h => ih (BitVec.ofNat 256 i) a.1 h) _ _ _ _ ok
  | _ => exact ok


theorem Method.call_ok {m : Method ι} {args : Values m.params} {out : m.result.denote × State}
    (ok : m.call args c s = .ok out) : (Fn.apply m.body args).run c s = .ok out :=
  Stmt.indexed_ok _ ok

theorem Stmt.Avoids.indexed {r : Region} {name : String} {x : Stmt Ty.denote ι τ}
    (h : Stmt.Avoids r name x) : Stmt.Avoids r name x.indexed := by
  induction h with
  | bind _ _ a b => exact .bind a b
  | ite _ _ a b => exact .ite a b
  | loop _ body => exact .loop body
  | load p =>
    exact p.path.protect_preserves p.region p.name p.info (P := Stmt.Avoids r name)
      (.load p) fun _ _ k => .bind (.load _) fun _ => .ite k (.panic 0x32)
  | store p v ne =>
    exact p.path.protect_preserves p.region p.name p.info (P := Stmt.Avoids r name)
      (.store p v ne) fun _ _ k => .bind (.load _) fun _ => .ite k (.panic 0x32)
  | _ => simp only [Stmt.indexed]; constructor <;> assumption

end Omegyu
