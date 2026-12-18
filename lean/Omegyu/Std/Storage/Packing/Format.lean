import Omegyu.Std.Storage.Packing.Range

/-!
# Composable storage formats

The value type fixes the public meaning. A format reserves a contiguous
range of bits from an incoming cursor and keeps any remaining data, such
as a dynamic byte string, in a typed component beside it. A pure bit
format uses the empty tuple for that component. No ABI type changes.

The operations on words interpret the layout in Lean. Their expression
counterparts build ordinary DSL code. Each format carries the round trip,
independence from unrelated bits, preservation of every surrounding bit
and the three evaluation laws. Custom formats have the same obligations.
-/

namespace Omegyu.Std.Packing

/-- A total format can omit a runtime guard. A partial one must check
the actual precondition before any bits are stored. -/
inductive Check (τ : Ty) (Fits : τ.denote → Prop) where
  | all (total : ∀ x, Fits x)
  | test (condition : {V : Ty → Type} → Expr V τ → Expr V .bool)
      (correct : ∀ {c x} {e : Expr Ty.denote τ}, e.eval c = .ok x →
        ∃ b, (condition e).eval c = .ok b ∧ (b = true ↔ Fits x))

/-- A field format at every alignment. `Fits` describes the values in
its range, including any checked narrowing of an arena index. -/
structure Format (τ : Ty) where
  stop : Nat → Nat
  advance : ∀ p, p ≤ stop p
  side : Ty
  Fits : τ.denote → Prop
  check : Check τ Fits
  put : Nat → τ.denote → Words → Words
  save : τ.denote → side.denote
  read : Nat → Words → side.denote → τ.denote
  replace : {V : Ty → Type} → Nat → Expr V τ → Inputs V → Inputs V
  keep : {V : Ty → Type} → Expr V τ → Expr V side
  extract : {V : Ty → Type} → Nat → Inputs V → Expr V side → Expr V τ
  frame : ∀ p x w, Frame (put p x w) w p (stop p)
  congr : ∀ {p w z}, Agree w z p (stop p) → ∀ a, read p w a = read p z a
  read_put : ∀ p x, Fits x → ∀ w, read p (put p x w) (save x) = x
  replace_eval : ∀ {c x} {e : Expr Ty.denote τ} {w es}, Fits x →
    e.eval c = .ok x → Represents c es w → ∀ p, Represents c (replace p e es) (put p x w)
  keep_eval : ∀ {c x} {e : Expr Ty.denote τ}, Fits x → e.eval c = .ok x →
    (keep e).eval c = .ok (save x)
  extract_eval : ∀ {c a} {e : Expr Ty.denote side} {w es},
    e.eval c = .ok a → Represents c es w → ∀ p, (extract p es e).eval c = .ok (read p w a)

/-- A total logical interpretation with an optional runtime range check.
Narrowing must preserve every value admitted by the declared predicate. -/
structure Scalar (τ : Ty) (n : Fin 257) where
  Fits : τ.denote → Prop
  check : Check τ Fits
  bits : τ.denote → BitVec n.val
  value : BitVec n.val → τ.denote
  encode : {V : Ty → Type} → Expr V τ → Expr V (.uint n)
  decode : {V : Ty → Type} → Expr V (.uint n) → Expr V τ
  roundtrip : ∀ x, Fits x → value (bits x) = x
  encode_eval : ∀ {c x} {e : Expr Ty.denote τ}, Fits x → e.eval c = .ok x →
    (encode e).eval c = .ok (bits x)
  decode_eval : ∀ {c x} {e : Expr Ty.denote (.uint n)}, e.eval c = .ok x →
    (decode e).eval c = .ok (value x)

end Omegyu.Std.Packing
