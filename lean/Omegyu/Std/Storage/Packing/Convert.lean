import Omegyu.Logic.Encoding
import Omegyu.Std.Storage.Packing.Image

/-!
# Interpreting a value through its storage shape

One interpretation supplies both the host decoder and the DSL
operations. Splitting a product preserves the complete source, and
a format checks its bounds before passing its image on to storage.
-/

namespace Omegyu.Std.Packing

variable {V : Ty → Type} {a b t : Ty}

structure Access (t : Ty) where
  storage : Shape
  info : StorageInfo storage
  decode : storage.denote → t.denote
  read : {V : Ty → Type} → {ι : Operand} → Ref V storage → Code V ι (Expr V t)
  write : {V : Ty → Type} → {ι : Operand} → Ref V storage → Expr V t → Code V ι Unit
  Fits : t.denote → Prop
  Sized : t.denote → Prop

namespace Access

@[reducible] def raw (t : Ty) : Access t where
  storage := .value t
  info := .raw
  decode := id
  read r := r.load
  write r x := r.set x
  Fits _ := True
  Sized := t.Fits

def pack (f : Format t) (inner : Access f.storage) : Access t where
  storage := inner.storage
  info := inner.info
  decode x := f.decode (inner.decode x)
  read r := do val (f.unpack (← inner.read r))
  write r x := do inner.write r (← f.pack x)
  Fits x := f.Fits x ∧ inner.Fits (f.encode x)
  Sized x := inner.Sized (f.encode x)

def pair (src : Image a b) (l : Access a) (r : Access b) : Access src.ty where
  storage := .prod l.storage r.storage
  info := .pair l.info r.info
  decode x := src.join (l.decode x.1) (r.decode x.2)
  read p := do
    let x ← l.read p.fst
    let y ← r.read p.snd
    val (src.make x y)
  write p e := do
    let x ← val e
    l.write p.fst (src.left x)
    r.write p.snd (src.right x)
  Fits x := l.Fits (src.fst x) ∧ r.Fits (src.snd x)
  Sized x := l.Sized (src.fst x) ∧ r.Sized (src.snd x)

end Access

namespace View

def tuple : {ts : List Ty} → View V ts → Expr V (.tuple ts)
  | [], _ => .const ()
  | _ :: _, v => .cons (v .here) (tuple (tail v))

theorem tuple_eval {ts : List Ty} {v : View Ty.denote ts} {x : Values ts} {ctx : Context}
    (h : Holds ctx v x) : (tuple v).eval ctx = .ok x := by
  induction ts with
  | nil => cases x; rfl
  | cons t ts ih => exact bind_eval (h .here) (ih h.tail)

end View

/-- The head and tail of a tuple form a product without extra words. -/
def Image.cons (t : Ty) (ts : List Ty) : Image t (.tuple ts) where
  ty := .tuple (t :: ts)
  size := rfl
  join x xs := (x, xs)
  fst := Prod.fst
  snd := Prod.snd
  make e es := .cons e es
  left e := .get .here e
  right e := View.tuple (View.tail (View.project e))
  first _ _ := rfl
  second _ _ := rfl
  make_eval := View.bind_eval
  left_eval h := View.project_eval h .here
  right_eval h := View.tuple_eval (View.Holds.tail (View.project_eval h))

theorem Image.whole (a b : Ty) : ∀ x : (combine a b).ty.denote,
    (combine a b).join ((combine a b).fst x) ((combine a b).snd x) = x := by
  suffices (fun i : Image a b => ∀ x, i.join (i.fst x) (i.snd x) = x) (combine a b) from this
  unfold combine
  split
  · intro; rfl
  · split
    · intro; rfl
    · rintro ⟨x, y, ⟨⟩⟩
      rfl

end Omegyu.Std.Packing
