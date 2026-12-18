import Omegyu.Std.Storage.Packing

/-!
# Sequential storage words

A cursor counts bits from the start of an enclosing record. Each scalar
fits a single word. If the current word is too full, the next word starts
the field. There is no search for earlier holes.
-/

namespace Omegyu.Std.Packing

def slots (stop : Nat) : Nat := (stop + 255) / 256

abbrev Words := Nat → U256
abbrev Inputs (V : Ty → Type) := Nat → Expr V .u256

def bit (w : Words) (i : Nat) : Bool := (w (i / 256)).getLsbD (i % 256)

def Agree (w z : Words) (start stop : Nat) : Prop :=
  ∀ i, start ≤ i → i < stop → bit w i = bit z i

def Frame (w z : Words) (start stop : Nat) : Prop :=
  ∀ i, i < start ∨ stop ≤ i → bit w i = bit z i

def Represents (c : Context) (es : Inputs Ty.denote) (w : Words) : Prop :=
  ∀ i, (es i).eval c = .ok (w i)

namespace Range

variable {V : Ty → Type} {n : Fin 257}

/-- First possible start in declaration order. -/
def start (p : Nat) (n : Fin 257) : Nat :=
  if p % 256 + n.val ≤ 256 then p else (p / 256 + 1) * 256

def stop (p : Nat) (n : Fin 257) : Nat := start p n + n.val

theorem fits (p : Nat) (n : Fin 257) : start p n % 256 + n.val ≤ 256 := by
  unfold start
  split <;> omega

def plan (p : Nat) (n : Fin 257) : Packing where
  fields := [⟨start p n % 256, n.val⟩]
  fits := by simp only [List.mem_singleton]; rintro b rfl; exact fits p n
  apart := .cons (by simp) .nil

def field (p : Nat) (n : Fin 257) : (plan p n).Field n :=
  ⟨⟨0, Nat.zero_lt_succ _⟩, start p n % 256, rfl⟩

def read (n : Fin 257) (p : Nat) (w : Words) : BitVec n.val :=
  (field p n).read (w (start p n / 256))

def extract (n : Fin 257) (p : Nat) (es : Inputs V) : Expr V (.uint n) :=
  (field p n).extract (es (start p n / 256))

def put (n : Fin 257) (p : Nat) (x : BitVec n.val) (w : Words) : Words := fun i =>
  if i = start p n / 256 then (field p n).put (w i) x else w i

def replace (p : Nat) (x : Expr V (.uint n)) (es : Inputs V) : Inputs V := fun i =>
  if i = start p n / 256 then (field p n).replace (es i) x else es i

end Range
end Omegyu.Std.Packing
