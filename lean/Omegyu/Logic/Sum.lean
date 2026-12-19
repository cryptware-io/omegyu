import Omegyu.Logic.Simp
import Omegyu.Logic.Storage

/-!
# Laws of sums in storage

A sum keeps one tag, the index of the alternative it holds, and a structure
for each alternative.  `Ref.cases` reads the tag once and runs the branch of
the alternative whose index it is, at that alternative's place, in the same
state; from the number of alternatives on it fails with `invalidTag`,
Solidity's panic for an invalid enum value.  `Ref.select` writes the tag and
nothing else, so each alternative holds what it last held
(`State.view_set_select`), and `cases` after `select` runs the branch
selected.  Neither writes a place of another root (`Stmt.Avoids`).  The sum
is the place the code's reference names (`u.eval c = .ok p`): in either
region, at a root or inside another structure.

Mutations the proofs reject, each tried as a well-typed change to
`Omegyu/Dsl/Code.lean`:

* `Branches.dispatch` comparing the tag with the next index (`i + 1`):
  `cases_run` and `cases_invalid` fail.
* `Branches.dispatch` running the last alternative's branch without
  comparing, as a default: `cases_invalid` fails.
* `Ref.select` writing the index plus one: `select_run` fails, on which
  `cases_select` rests.
-/

namespace Omegyu.Ref

open Omegyu

variable {ι : Operand} {alts : List Shape} {a : Shape} {τ ρ : Ty} {c : Context} {s : State}

private theorem eq_ofNat_iff {t : U256} {i : Nat} (small : i < 2 ^ 256) :
    t = BitVec.ofNat 256 i ↔ t.toNat = i := by
  constructor
  · intro same
    rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  · intro same
    apply BitVec.eq_of_toNat_eq
    rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- The comparisons from index `i` on run the branch of the alternative
whose index the tag is. -/
private theorem dispatch_run {t : U256} :
    {rest : List Shape} → (i : Nat) → (place : ∀ {b : Shape}, Shape.Alt rest b → Ref Ty.denote b) →
      (bs : Branches Ty.denote ι τ rest) → (m : Shape.Alt rest a) → t.toNat = i + m.index →
      (bs.dispatch (.var t) i rest place).run c s = (bs.get m (place m)).toStmt.run c s
  | _ :: _, i, place, (f, fs), .here, tag => by
    simp only [Shape.Alt.index, Nat.add_zero] at tag
    have small : i < 2 ^ 256 := by have := t.isLt; omega
    have hit : t = BitVec.ofNat 256 i := (eq_ofNat_iff small).mpr tag
    simp only [Branches.dispatch, Stmt.run, Expr.eval, BinOp.eval, hit, decide_true, pure_bind,
      ↓reduceIte, Branches.get]
  | _ :: _, i, place, (f, fs), .there m, tag => by
    simp only [Shape.Alt.index] at tag
    have miss : ¬t = BitVec.ofNat 256 i := fun hit => by
      have small : i < 2 ^ 256 := by have := t.isLt; omega
      have := (eq_ofNat_iff small).mp hit
      omega
    have later := dispatch_run (t := t) (i + 1) (fun m => place (.there m)) fs m (by omega)
    simp only [Branches.dispatch, Stmt.run, Expr.eval, BinOp.eval, miss, decide_false,
      pure_bind, Bool.false_eq_true, ↓reduceIte, Branches.get, later]

/-- The comparisons from index `i` on fail when the tag is past the last
alternative. -/
private theorem dispatch_invalid {t : U256} :
    (rest : List Shape) → (i : Nat) → (place : ∀ {b : Shape}, Shape.Alt rest b → Ref Ty.denote b) →
      (bs : Branches Ty.denote ι τ rest) → i + rest.length ≤ t.toNat →
      (bs.dispatch (.var t) i rest place).run c s = .error (.panic invalidTag)
  | [], _, _, (), _ => rfl
  | _ :: as, i, place, (f, fs), past => by
    have miss : ¬t = BitVec.ofNat 256 i := fun hit => by
      have small : i < 2 ^ 256 := by have := t.isLt; simp at past; omega
      have := (eq_ofNat_iff small).mp hit
      simp at past
      omega
    have later := dispatch_invalid (t := t) as (i + 1) (fun m => place (.there m)) fs
      (by simp only [List.length_cons] at past; omega)
    simp only [Branches.dispatch, Stmt.run, Expr.eval, BinOp.eval, miss, decide_false,
      pure_bind, Bool.false_eq_true, ↓reduceIte, later]

variable {u : Ref Ty.denote (.sum alts)} {p : Place (.sum alts)} {bs : Branches Ty.denote ι τ alts}

/-- `cases` when the tag is an alternative's index runs that alternative's
branch at its place. -/
theorem cases_run (hu : u.eval c = .ok p) (m : Shape.Alt alts a)
    (tag : (s.get p.tag).toNat = m.index) (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
    (u.cases bs ρ k).run c s = (Code.stmt (bs.get m (u.alt m)).toStmt ρ k).run c s := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hu
  simp only [State.get, Place.tag] at tag
  simp only [Ref.cases, Ref.load, Code.stmt, evm_simp, hpath]
  rw [dispatch_run 0 _ bs m (by simpa using tag)]
  rfl

/-- `cases` when the tag is from the number of alternatives on fails with
`invalidTag`, whatever follows. -/
theorem cases_invalid (hu : u.eval c = .ok p) (tag : alts.length ≤ (s.get p.tag).toNat)
    (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
    (u.cases bs ρ k).run c s = .error (.panic invalidTag) := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hu
  simp only [State.get, Place.tag] at tag
  simp only [Ref.cases, Ref.load, Code.stmt, evm_simp, hpath]
  rw [dispatch_invalid alts 0 _ bs (by simpa using tag)]
  rfl

/-- `select` writes the alternative's index to the tag, and nothing else,
and gives the alternative's place. -/
theorem select_run (hu : u.eval c = .ok p) (m : Shape.Alt alts a)
    (k : Ref Ty.denote a → Stmt Ty.denote ι ρ) :
    (u.select m ρ k).run c s = (k (u.alt m)).run c (s.set p.tag (BitVec.ofNat 256 m.index)) := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok hu
  simp only [Ref.select, Ref.set, evm_simp, hpath]

/-- `cases` after `select` runs the selected alternative's branch, at its
place as the alternative last held it. -/
theorem cases_select (hu : u.eval c = .ok p) (m : Shape.Alt alts a) (small : m.index < 2 ^ 256)
    (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
    ((do let _ ← u.select m; u.cases bs : Code Ty.denote ι (Expr Ty.denote τ)) ρ k).run c s
      = (Code.stmt (bs.get m (u.alt m)).toStmt ρ k).run c
        (s.set p.tag (BitVec.ofNat 256 m.index)) := by
  show (u.select m ρ fun _ => u.cases bs ρ k).run c s = _
  rw [select_run hu]
  refine cases_run hu m ?_ k
  rw [State.get, State.set, State.read_write_same _ _ _ _ _ _ (Ty.fits_uint _ _)]
  exact Nat.mod_eq_of_lt small

/-! ## Nothing outside the sum is written -/

section Avoids

variable (u : Ref Ty.denote (.sum alts)) {region : Region} {name : String}

private theorem dispatch_avoids {t : U256} :
    (rest : List Shape) → (i : Nat) → (place : ∀ {b : Shape}, Shape.Alt rest b → Ref Ty.denote b) →
      (bs : Branches Ty.denote ι τ rest) →
      (∀ {b : Shape} (m : Shape.Alt rest b) r, (bs.get m r).toStmt.Avoids region name) →
      (bs.dispatch (.var t) i rest place).Avoids region name
  | [], _, _, (), _ => .panic _
  | _ :: as, i, place, (_, fs), each =>
    .ite (each .here _)
      (dispatch_avoids as (i + 1) (fun m => place (.there m)) fs fun m r => each (.there m) r)

/-- `cases` writes no place of a root its branches do not write. -/
theorem cases_avoids
    (each : ∀ {b : Shape} (m : Shape.Alt alts b) r, (bs.get m r).toStmt.Avoids region name)
    {k : Expr Ty.denote τ → Stmt Ty.denote ι ρ} (rest : ∀ x, (k x).Avoids region name) :
    (u.cases bs ρ k).Avoids region name :=
  .bind (.load _) fun _ => .bind (dispatch_avoids alts 0 _ bs each) fun _ => rest _

/-- `select` writes no place of a root but the sum's. -/
theorem select_avoids (m : Shape.Alt alts a) (apart : u.region ≠ region ∨ u.name ≠ name)
    {k : Ref Ty.denote a → Stmt Ty.denote ι ρ} (rest : ∀ r, (k r).Avoids region name) :
    (u.select m ρ k).Avoids region name :=
  .bind (.store _ _ apart) fun _ => rest _

end Avoids

end Omegyu.Ref
