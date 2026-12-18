import Omegyu.Std.Storage.Packing.Product

/-!
# Storage for a finite prefix of words

Represent a single word directly. A longer block is the ordinary DSL
tuple of exactly that many words. Access past the block reads zero in
the mathematical model and generates no storage access.
-/

namespace Omegyu.Std.Packing

structure Block (n : Nat) where
  ty : Ty
  size : ty.size = n
  take : Words → ty.denote
  words : ty.denote → Words
  intro : {V : Ty → Type} → Inputs V → Expr V ty
  project : {V : Ty → Type} → Expr V ty → Inputs V
  prefix_eq : ∀ w i, i < n → words (take w) i = w i
  intro_eval : ∀ {c w es}, Represents c es w → (intro es).eval c = .ok (take w)
  project_eval : ∀ {c x} {e : Expr Ty.denote ty}, e.eval c = .ok x →
    Represents c (project e) (words x)

namespace Block

variable {V : Ty → Type} {c : Context} {n : Nat}

abbrev types (n : Nat) := List.replicate n Ty.u256

def takeWords : (n : Nat) → Words → Values (types n)
  | 0, _ => ()
  | k + 1, w => (w 0, takeWords k fun j => w (j + 1))

def values : (n : Nat) → Values (types n) → Words
  | 0, _, _ => 0
  | _ + 1, x, 0 => x.1
  | k + 1, x, i + 1 => values k x.2 i

def build : (n : Nat) → Inputs V → Expr V (.tuple (types n))
  | 0, _ => .const ()
  | k + 1, es => .cons (es 0) (build k fun j => es (j + 1))

def inputs : (n : Nat) → View V (types n) → Inputs V
  | 0, _, _ => .const 0
  | _ + 1, v, 0 => v .here
  | k + 1, v, i + 1 => inputs k (View.tail v) i

theorem prefix_values (w : Words) (i : Nat) (hi : i < n) :
    values n (takeWords n w) i = w i := by
  induction n generalizing i w with
  | zero => contradiction
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (fun j => w (j + 1)) i (Nat.lt_of_succ_lt_succ hi)

theorem build_eval {es : Inputs Ty.denote} {w : Words} (h : Represents c es w) :
    (build n es).eval c = .ok (takeWords n w) := by
  induction n generalizing es w with
  | zero => rfl
  | succ n ih =>
    exact View.bind_eval (h 0) (ih (es := fun j => es (j + 1))
      (w := fun j => w (j + 1)) (fun j => h (j + 1)))

theorem inputs_eval {v : View Ty.denote (types n)} {xs : Values (types n)}
    (h : View.Holds c v xs) : Represents c (inputs n v) (values n xs) := by
  intro i
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => exact h .here
    | succ i => exact ih h.tail i

def tuple (n : Nat) : Block n where
  ty := .tuple (types n)
  size := by
    change Values.size (types n) = n
    induction n with
    | zero => rfl
    | succ k ih =>
      change 1 + Values.size (types k) = _
      omega
  take := takeWords n
  words := values n
  intro := build n
  project e := inputs n (View.project e)
  prefix_eq := prefix_values
  intro_eval := build_eval
  project_eval h := inputs_eval (View.project_eval h)

def single : Block 1 where
  ty := .u256
  size := rfl
  take w := w 0
  words x i := if i = 0 then x else 0
  intro es := es 0
  project e i := if i = 0 then e else .const 0
  prefix_eq := by
    intro w i hi
    have : i = 0 := by omega
    subst i
    rfl
  intro_eval h := h 0
  project_eval := by
    intro c x e h i
    dsimp only
    split
    · exact h
    · rfl

def ofSize : (n : Nat) → Block n
  | 1 => single
  | n => tuple n

end Block
end Omegyu.Std.Packing
