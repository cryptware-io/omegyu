import Omegyu.Std.Storage.Packing.Product

/-!
# Fixed arrays use the element layout repeatedly

A vector projects its elements at constant indices. Rebuilding the
original vector after reading uses the same typed tuple conversion as
the ordinary DSL vector constructor.
-/

namespace Omegyu.Std.Packing

namespace Vector

variable {τ : Ty} {V : Ty → Type} {m : Nat} {pos : 0 < m} {c : Context}

def fields (f : Format τ) : (n : Nat) → Fields (List.replicate n τ)
  | 0 => .nil
  | n + 1 => .cons f (fields f n)

def values : (n : Nat) → (xs : List τ.denote) → xs.length = n →
    Values (List.replicate n τ)
  | 0, _, _ => ()
  | n + 1, x :: xs, h => (x, values n xs (Nat.succ.inj h))

theorem recover (n : Nat) (xs : List τ.denote) (h : xs.length = n) :
    Values.ofReplicate (a := τ) n (values n xs h) = xs := by
  induction n generalizing xs with
  | zero => symm; exact List.eq_nil_of_length_eq_zero h
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact congrArg (x :: ·) (ih xs (Nat.succ.inj h))

def project (e : Expr V (.vector τ m pos)) (k : Nat) :
    (n : Nat) → View V (List.replicate n τ)
  | 0, _, m => nomatch m
  | _ + 1, _, .here => .bin .index e (.const (BitVec.ofNat 256 k))
  | n + 1, _, .there j => project e (k + 1) n j

theorem project_eval {e : Expr Ty.denote (.vector τ m pos)}
    {x : (Ty.vector τ m pos).denote} (h : e.eval c = .ok x) (small : m ≤ 2 ^ 256)
    (k n : Nat) (xs : List τ.denote) (size : xs.length = n) (suffix : x.1.drop k = xs) :
    View.Holds c (project e k n) (values (τ := τ) n xs size) := by
  induction n generalizing k xs with
  | zero => intro t j; cases j
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons a as =>
      intro t j
      cases j with
      | here =>
        have head : x.1[k]? = some a := by
          rw [← Nat.add_zero k, ← List.getElem?_drop, suffix]
          rfl
        have bound : k < 2 ^ 256 := by
          have len := List.getElem?_eq_some_iff.mp head
          have := len.choose
          have := x.2
          omega
        simp only [project, Expr.eval, h, Except.ok_bind, Except.pure_eq, BinOp.eval,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, head]
        rfl
      | there j =>
        have next : x.1.drop (k + 1) = as := by
          rw [← List.drop_drop, suffix]
          rfl
        exact ih (k + 1) as (Nat.succ.inj size) next j

end Vector

def Format.vector {τ : Ty} (f : Format τ) (n : Nat) (pos : 0 < n)
    (small : n ≤ 2 ^ 256) : Format (.vector τ n pos) :=
  let fs := Vector.fields f n
  { stop := fs.stop
    advance := fs.advance
    side := .tuple fs.sides
    Fits := fun x => fs.Fits (Vector.values n x.1 x.2)
    check := if h : fs.unconditional then .all (fun _ => fs.total h _) else
      .test (fun e => fs.test (Vector.project e 0 n))
        (fun h => fs.test_eval (Vector.project_eval h small 0 n _ _ rfl))
    put := fun p x => fs.put p (Vector.values n x.1 x.2)
    save := fun x => fs.save (Vector.values n x.1 x.2)
    read := fun p w a => ⟨Values.ofReplicate n (fs.read p w a),
      Values.length_ofReplicate n _⟩
    replace := fun p e => fs.replace p (Vector.project e 0 n)
    keep := fun e => fs.keep (Vector.project e 0 n)
    extract := fun p es e =>
      .un (.ofTuple rfl) (fs.extract [] p es (View.project e))
    frame := fun p _ w => fs.frame p _ w
    congr := fun h _ => Subtype.ext (congrArg (Values.ofReplicate n) (fs.congr h _))
    read_put := by
      intro p x ok w
      apply Subtype.ext
      dsimp only
      rw [fs.read_put p _ ok, Vector.recover]
    replace_eval := fun ok h => fs.replace_eval ok (Vector.project_eval h small 0 n _ _ rfl)
    keep_eval := fun ok h => fs.keep_eval (Vector.project_eval h small 0 n _ _ rfl) ok
    extract_eval := by
      intro c x e w es h words p
      rw [Expr.eval, fs.extract_eval [] (View.project_eval h) words]
      rfl }

end Omegyu.Std.Packing
