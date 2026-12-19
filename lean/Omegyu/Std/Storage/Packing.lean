import Omegyu.Dsl.Code

/-!
# Named fields in a storage word

A packing owns one word. Field offsets count bits from the least significant
end. A field belongs to its packing and carries its width into code. Reads
and writes expand to ordinary expressions and statements, including under a
mapping or inside a record. No call can intervene between the load and store.
-/

namespace Omegyu

/-- Place a root at an exact slot in its region. -/
def Root.atSlot (r : Root σ) (slot : Nat) : Placed := ⟨r.decl, slot⟩

/-- Place a root at an ERC-7201 namespace in its region. -/
def Root.atNamespace (r : Root σ) (name : String) : Placed :=
  r.atSlot (Layout.namespaceSlot name)

namespace Std

namespace Packing

/-- Check computed offsets and widths before exposing fields. -/
def checked (fields : List Bits) : Option Packing :=
  if h : (∀ b ∈ fields, b.Fits) ∧ fields.Pairwise Bits.Apart then
    some ⟨fields, h.1, h.2⟩
  else none

structure Field (p : Packing) (width : Fin 257) where
  index : Fin p.fields.length
  offset : Nat
  selected : p.fields.get index = ⟨offset, width.val⟩ := by rfl

variable {p : Packing} {V : Ty → Type} {n : Fin 257}

namespace Field

theorem fits (f : p.Field n) : f.offset + n.val ≤ 256 := by
  have h := p.fits _ (List.get_mem _ f.index)
  rw [f.selected] at h
  exact h

/-- The mask of precisely the bits allocated to the field. -/
def mask (f : p.Field n) : U256 :=
  (BitVec.allOnes n.val).setWidth 256 <<< f.offset

/-- Extract the low bits after shifting the field down. -/
def extract (f : p.Field n) (word : Expr V .u256) : Expr V (.uint n) :=
  .un (.cast (.uint 256) (.uint n))
    (.bin .shr word (.const (BitVec.ofNat 256 f.offset)))

/-- The argument already has the field's width. Widening it fills with zeros. -/
def replace (f : p.Field n) (word : Expr V .u256) (x : Expr V (.uint n)) : Expr V .u256 :=
  .bin .bitOr (.bin .bitAnd word (.const (~~~f.mask)))
    (.bin .shl (.un (.cast (.uint n) (.uint 256)) x)
      (.const (BitVec.ofNat 256 f.offset)))

def read (f : p.Field n) (w : U256) : BitVec n.val :=
  (w >>> f.offset).setWidth n.val

def put (f : p.Field n) (w : U256) (x : BitVec n.val) : U256 :=
  (w &&& ~~~f.mask) ||| (x.setWidth 256 <<< f.offset)

end Field

/-- A projection into the word, retaining the layout that authorizes it. -/
structure Member (V : Ty → Type) (n : Fin 257) where
  plan : Packing
  word : Ref V (.value .u256)
  field : plan.Field n

def Member.load (s : Member V n) : Code V ι (Expr V (.uint n)) := do
  val (s.field.extract (← s.word.load))

def Member.set (s : Member V n) (x : Expr V (.uint n)) : Code V ι Unit := do
  s.word.set (s.field.replace (← s.word.load) x)

end Packing
end Std

/-- A packed field starting at a given bit, counted from the low end. -/
def AtBit (_offset : Nat) (α : Type) := α

/-- A record of roots with a layout and a typed view of the same roots. -/
class Storage (α : Type) (S : outParam ((Ty → Type) → Type)) where
  layout : Layout
  store : {V : Ty → Type} → S V

end Omegyu
