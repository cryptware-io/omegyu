import Omegyu.Std.Storage.Packing.Block

/-!
# A packed value in a typed storage place

A record of only bit fields has no side data. Otherwise the product of
the word block and its typed side data is an ordinary storage value. The
two parts can be recovered independently.
-/

namespace Omegyu.Std.Packing

/-- An invertible combination of two typed values. -/
structure Image (a b : Ty) where
  ty : Ty
  size : ty.size = a.size + b.size
  join : a.denote → b.denote → ty.denote
  fst : ty.denote → a.denote
  snd : ty.denote → b.denote
  make : {V : Ty → Type} → Expr V a → Expr V b → Expr V ty
  left : {V : Ty → Type} → Expr V ty → Expr V a
  right : {V : Ty → Type} → Expr V ty → Expr V b
  first : ∀ x y, fst (join x y) = x
  second : ∀ x y, snd (join x y) = y
  make_eval : ∀ {c x y} {l : Expr Ty.denote a} {r : Expr Ty.denote b},
    l.eval c = .ok x → r.eval c = .ok y → (make l r).eval c = .ok (join x y)
  left_eval : ∀ {c x} {e : Expr Ty.denote ty}, e.eval c = .ok x → (left e).eval c = .ok (fst x)
  right_eval : ∀ {c x} {e : Expr Ty.denote ty}, e.eval c = .ok x → (right e).eval c = .ok (snd x)

namespace Image

mutual
def empty : Ty → Bool
  | .tuple ts _ => emptyFields ts
  | _ => false

def emptyFields : List Ty → Bool
  | [] => true
  | t :: ts => empty t && emptyFields ts
end

mutual
theorem empty_unique : (t : Ty) → empty t = true → t.size = 0 ∧ ∀ x : t.denote, x = t.zero
  | .tuple ts _, h => emptyFields_unique ts h
  | .uint _, h | .int _, h | .fixed _, h | .bool, h | .address, h | .wide _, h
  | .sum .., h | .array _, h | .vector .., h | .bytes, h | .string, h => by cases h

theorem emptyFields_unique : (ts : List Ty) → emptyFields ts = true →
    Values.size ts = 0 ∧ ∀ x : Values ts, x = Values.zero ts
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | t :: ts, h => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨w, unique⟩ := empty_unique t a
    obtain ⟨ws, rest⟩ := emptyFields_unique ts b
    exact ⟨by rw [Values.size, w, ws], fun _ => Prod.ext (unique _) (rest _)⟩
end

def pair (a b : Ty) : Image a b where
  ty := .tuple [a,b]
  size := rfl
  join x y := (x,y,())
  fst x := x.1
  snd x := x.2.1
  make x y := .cons x (.cons y (.const ()))
  left e := .get .here e
  right e := .get (.there .here) e
  first _ _ := rfl
  second _ _ := rfl
  make_eval h g := View.bind_eval h (View.bind_eval g rfl)
  left_eval h := View.project_eval h .here
  right_eval h := View.project_eval h (.there .here)

def combine (a b : Ty) : Image a b :=
  if h : empty b then {
    ty := a
    size := by rw [(empty_unique b h).1, Nat.add_zero]
    join := fun x _ => x
    fst := id
    snd := fun _ => b.zero
    make := fun x _ => x
    left := id
    right := fun _ => .const b.zero
    first := fun _ _ => rfl
    second := fun _ y => ((empty_unique b h).2 y).symm
    make_eval := fun h _ => h
    left_eval := fun h => h
    right_eval := fun _ => rfl }
  else if h : empty a then {
    ty := b
    size := by rw [(empty_unique a h).1, Nat.zero_add]
    join := fun _ y => y
    fst := fun _ => a.zero
    snd := id
    make := fun _ y => y
    left := fun _ => .const a.zero
    right := id
    first := fun x _ => ((empty_unique a h).2 x).symm
    second := fun _ _ => rfl
    make_eval := fun _ h => h
    left_eval := fun _ => rfl
    right_eval := fun h => h }
  else pair a b

end Image

namespace Format

variable {τ : Ty} {V : Ty → Type} {ι : Operand} (f : Format τ)

def block : Block (slots (f.stop 0)) := .ofSize _

def image : Image f.block.ty f.side := .combine _ _

abbrev storage : Ty := f.image.ty

def encode (x : τ.denote) : f.storage.denote :=
  f.image.join (f.block.take (f.put 0 x fun _ => 0)) (f.save x)

def decode (x : f.storage.denote) : τ.denote :=
  f.read 0 (f.block.words (f.image.fst x)) (f.image.snd x)

def build (e : Expr V τ) : Expr V f.storage :=
  f.image.make (f.block.intro (f.replace 0 e fun _ => .const 0)) (f.keep e)

def unpack (e : Expr V f.storage) : Expr V τ :=
  f.extract 0 (f.block.project (f.image.left e)) (f.image.right e)

/-- Evaluate the argument even for an empty representation. A failed
range check is a numeric overflow and leaves the continuation unreachable. -/
def pack (e : Expr V τ) : Code V ι (Expr V f.storage) := do
  let x ← val e
  match f.check with
  | .all _ => val (f.build x)
  | .test ok _ => do
    requireElse (ok x) (panicWith 0x11)
    val (f.build x)

end Format
end Omegyu.Std.Packing
