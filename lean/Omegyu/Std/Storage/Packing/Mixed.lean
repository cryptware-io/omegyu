import Omegyu.Std.Storage.Packing.Inline
import Omegyu.Std.Storage.Packing.Focus
import Omegyu.Std.Storage.Packing.Nested

/-!
# Replaceable fields with inline bits and independent heads

Project the bits and the side data once. Give the ordinary record
traversal both pieces in the order of their first occupied leaves.
The field still supports one whole load and one whole assignment.
-/

namespace Omegyu

def CopyView.swap {α β γ : Type} {S T R : (Ty → Type) → Type}
    (v : CopyView (α × β) γ (fun V => S V × T V) R) :
    CopyView (β × α) γ (fun V => T V × S V) R where
  ty := v.ty
  save x := (v.save x).swap
  read x := v.read x.swap
  recover := v.recover
  decode := v.decode
  bind x := v.bind x.swap
  parts p := (v.parts p).swap
  inverse x := by rw [v.inverse]; rfl

end Omegyu

namespace Omegyu.Std.Packing

variable {V : Ty → Type} {ι : Operand} {t : Ty}

abbrev sideSchema (t : Ty) := (Change.ofType t).use

structure Mixed (V : Ty → Type) (t : Ty) where
  bits : Focus V (Inline.ofType t)
  side : Cell V (sideSchema t)

namespace Mixed

def load (p : Mixed V t) : Code V ι (Expr V t) := do
  val (Inline.assemble (t := t) (← p.bits.load) (← p.side.load))

def set (p : Mixed V t) (e : Expr V t) : Code V ι Unit := do
  let x ← val e
  p.bits.set (Inline.project x)
  p.side.set ((layout t).keep x)

private abbrev Bits (t : Ty) := (Inline.ofType t).denote
private abbrev Side (t : Ty) := (layout t).side.denote
private abbrev Left (t : Ty) := fun V => Focus V (Inline.ofType t)
private abbrev Right (t : Ty) := fun V => Cell V (sideSchema t)

variable {α : Type}

def view (t : Ty) (decode : t.denote → α) :
    CopyView (Bits t × Side t) α (fun V => Left t V × Right t V) (fun V => Mixed V t) where
  ty := t
  save x := (Inline.take t x, (layout t).save x)
  read x := Inline.join t x.1 x.2
  recover := Inline.join_take t
  decode := decode
  bind x := ⟨x.1, x.2⟩
  parts p := (p.bits, p.side)
  inverse _ := rfl

mutual
/-- Ignore empty leading fields. An alternative tag is the first
inline scalar unless there is only one alternative. -/
def first : Ty → Option Bool
  | .tuple ts _ => firstOf ts
  | .sum [t] _ _ | .vector t _ _ => first t
  | .array _ | .wide _ | .string | .bytes => some true
  | t => if firstWidth t = 0 then none else some false

def firstOf : List Ty → Option Bool
  | [] => none
  | t :: ts => (first t).or (firstOf ts)
end

def components (t : Ty) (decode : t.denote → α) :
    Components α (fun V => Mixed V t) :=
  let l : Components (Bits t) (Left t) := .inline (Binding.leaf (Inline.ofType t) id)
  let r : Components (Side t) (Right t) :=
    .root _ (sideSchema t).access.info (sideSchema t).access.decode (fun x => x)
  if first t = some true then .copied (view t decode).swap (.product r l)
  else .copied (view t decode) (.product l r)

end Mixed
end Omegyu.Std.Packing
