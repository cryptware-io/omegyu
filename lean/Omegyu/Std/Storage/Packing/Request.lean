import Omegyu.Lang.Ty

/-!
# Space needed by the inline part of a storage value

An interval has an inclusive start and an exclusive end, in bits. A
placement may leave gaps. Two successive members need disjoint ordered
intervals. Mutually exclusive alternatives can each use the entire
payload interval. Side data, including dynamic heads, is kept separately.
-/

namespace Omegyu.Std.Packing

inductive Request where
  | empty
  | scalar (width : Fin 257)
  | tag (alternatives : Nat)
  | seq (left right : Request)
  | overlay (left right : Request)

namespace Request

def Within (width : Fin 257) (p e : Nat) : Prop :=
  ∃ q, p ≤ q ∧ q % 256 + width.val ≤ 256 ∧ q + width.val ≤ e

/-- A scalar must be wholly inside one word. A tag may use any width
that distinguishes the constructors, including zero for a singleton. -/
def Fits : Request → Nat → Nat → Prop
  | .empty, p, e => p ≤ e
  | .scalar width, p, e => Within width p e
  | .tag count, p, e =>
    ∃ width : Fin 257, count ≤ 2 ^ width.val ∧ Within width p e
  | .seq a b, p, e => ∃ mid, Fits a p mid ∧ Fits b mid e
  | .overlay a b, p, e => Fits a p e ∧ Fits b p e

def sequence : List Request → Request
  | [] => .empty
  | r :: rs => .seq r (sequence rs)

def alternatives : List Request → Request
  | [] => .empty
  | r :: rs => .overlay r (alternatives rs)

/-- Empty sums and discriminators wider than the DSL's word use their
native representation in side storage. -/
def sum (rs : List Request) : Request :=
  if rs.length = 0 ∨ 2 ^ 256 < rs.length then .empty
  else .seq (.tag rs.length) (alternatives rs)

mutual
/-- The public type determines the order and widths, independently of
the storage codec and its choice of offsets. -/
def ofType : Ty → Request
  | .uint n | .int n => .scalar n
  | .bool => .scalar 1
  | .address => .scalar 160
  | .fixed n => .scalar ⟨8 * n.val, by omega⟩
  | .tuple ts _ => sequence (ofTypes ts)
  | .sum ts _ _ => sum (ofTypes ts)
  | .vector t n _ =>
    if n ≤ 2 ^ 256 then sequence (List.replicate n (ofType t)) else .empty
  | .bytes | .string | .wide _ | .array _ => .empty

def ofTypes : List Ty → List Request
  | [] => []
  | t :: ts => ofType t :: ofTypes ts
end

/-- Exact capacity for every incoming alignment. -/
def Tight (r : Request) (stop : Nat → Nat) : Prop :=
  ∀ p e, r.Fits p e ↔ stop p ≤ e

end Request
end Omegyu.Std.Packing
