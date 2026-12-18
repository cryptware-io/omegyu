import Omegyu.Compile.Law.Lower.Footprint

/-!
# The physical words of a source value

The source's `Ty.encode` stores dynamic data inline. In either EVM storage
region, each byte string and dynamic array has one header. Its payload,
if any, starts at the hash of that header's slot. `Image` describes only
live words, so shortening a value never requires clearing discarded data.
-/

namespace Omegyu

namespace Compile.Sim

/-- A relative trace and the word kept there. -/
abbrev Image := Slot.Trace → U256 → Prop

namespace Image

def row (ws : List U256) : Image :=
  fun t w => t.1 = [] ∧ ws[t.2]? = some w

def after (n : Nat) (a : Image) : Image :=
  fun t w => ∃ u, t = Slot.shift n u ∧ a u w

def pair (a : Image) (n : Nat) (b : Image) : Image :=
  fun t w => a t w ∨ after n b t w

def header (h : U256) (body : Image) : Image :=
  fun t w => row [h] t w ∨ ∃ u : Slot.Trace, t = (⟨[], 0⟩ :: u.1, u.2) ∧ body u w

def many {α : Type} (size : Nat) (one : α → Image) (xs : List α) : Image :=
  fun t w => ∃ (i : Nat) (hi : i < xs.length), after (i * size) (one xs[i]) t w

def text (bs : List UInt8) : Image :=
  if bs.length < 32 then
    row [Bytes.toWord bs ||| BitVec.ofNat 256 (2 * bs.length)]
  else header (BitVec.ofNat 256 (2 * bs.length + 1)) (row (Bytes.pack bs))

end Image
end Compile.Sim

open Compile.Sim

mutual
/-- Storage is recursive only where a dynamic component needs its own header. -/
def Ty.image : (τ : Ty) → τ.denote → Image
  | .string, v | .bytes, v => Image.text v
  | .array a, xs => Image.header (BitVec.ofNat 256 xs.length) (Image.many a.size a.image xs)
  | .tuple ts _, xs =>
    if Values.dynamic ts then Values.image ts xs else Image.row (Values.words ts xs)
  | .vector a _ _, xs =>
    if a.dynamic then Image.many a.size a.image xs.1 else Image.row (xs.1.flatMap a.encode)
  | .sum ts _ _, x =>
    let tag := Limbs.ofNat (Ty.tagWords ts.length) (Choice.index ts x)
    let xs := Choice.spread ts x
    if Values.dynamic ts then Image.pair (Image.row tag) tag.length (Values.image ts xs)
    else Image.row (tag ++ Values.words ts xs)
  | τ, x => Image.row (τ.encode x)

def Values.image : (ts : List Ty) → Values ts → Image
  | [], _ => Image.row []
  | t :: ts, (x, xs) => Image.pair (t.image x) t.size (Values.image ts xs)
end

/-- Every static type uses the source words in order. -/
theorem Ty.image_static (τ : Ty) (x : τ.denote) (st : τ.dynamic = false) :
    τ.image x = Image.row (τ.encode x) := by
  cases τ <;> simp_all [Ty.image, Ty.dynamic, Ty.encode]

mutual
/-- Bounds on live buffers. The count of a zero-width array needs only a
word, irrespective of how many elements it describes. -/
def Ty.StorageFits : (τ : Ty) → τ.denote → Prop
  | .bytes, bs | .string, bs => bs.length < 2 ^ 64
  | .array a, xs => xs.length < 2 ^ 256 ∧ 32 * a.size * xs.length < 2 ^ 64 ∧
    ∀ x ∈ xs, a.StorageFits x
  | .tuple ts _, xs => Values.StorageFits ts xs
  | .vector a _ _, xs => ∀ x ∈ xs.1, a.StorageFits x
  | .sum ts _ _, x => Values.StorageFits ts (Choice.spread ts x)
  | _, _ => True

def Values.StorageFits : (ts : List Ty) → Values ts → Prop
  | [], _ => True
  | t :: ts, (x, xs) => t.StorageFits x ∧ Values.StorageFits ts xs
end

mutual
theorem Ty.fits_of_storage : (τ : Ty) → (x : τ.denote) → τ.StorageFits x → τ.Fits x
  | .bytes, _, h | .string, _, h => Nat.lt_trans h (by decide : 2 ^ 64 < 2 ^ 256)
  | .array a, _, h => ⟨h.1, fun x m => a.fits_of_storage x (h.2.2 x m)⟩
  | .tuple ts _, xs, h => Values.fits_of_storage ts xs h
  | .sum ts _ _, x, h => Values.fits_of_storage ts (Choice.spread ts x) h
  | .vector a _ _, _, h => fun x m => a.fits_of_storage x (h x m)
  | .uint _, _, _ | .int _, _, _ | .fixed _, _, _ | .wide _, _, _
  | .bool, _, _ | .address, _, _ => trivial
theorem Values.fits_of_storage :
    (ts : List Ty) → (xs : Values ts) → Values.StorageFits ts xs → Values.Fits ts xs
  | [], _, _ => trivial
  | t :: ts, (x, xs), h => ⟨t.fits_of_storage x h.1, Values.fits_of_storage ts xs h.2⟩
end

namespace Compile.Sim.Image

def Bounded (n : Nat) (a : Image) : Prop := ∀ t w, a t w → Slot.first t < n

theorem bounded_row (ws : List U256) : Bounded ws.length (row ws) := by
  rintro ⟨hs, i⟩ w ⟨empty, eq⟩
  change hs = [] at empty
  subst hs
  exact (List.getElem?_eq_some_iff.mp eq).choose

theorem bounded_header (h : U256) (body : Image) : Bounded 1 (header h body) := by
  rintro t w (here | ⟨u, rfl, _⟩)
  · exact bounded_row [h] _ _ here
  · exact Nat.zero_lt_one

theorem bounded_pair {n m : Nat} {a b : Image} (ha : Bounded n a) (hb : Bounded m b) :
    Bounded (n + m) (pair a n b) := by
  rintro t w (here | ⟨u, rfl, there⟩)
  · exact Nat.lt_of_lt_of_le (ha _ _ here) (Nat.le_add_right _ _)
  · rw [Slot.first_shift]
    exact Nat.add_lt_add_left (hb _ _ there) _

theorem bounded_many {α : Type} {size : Nat} {one : α → Image} (xs : List α)
    (ok : ∀ x, Bounded size (one x)) : Bounded (xs.length * size) (many size one xs) := by
  rintro t w ⟨i, hi, u, rfl, cell⟩
  rw [Slot.first_shift]
  have le := Nat.mul_le_mul_right size hi
  rw [Nat.succ_mul] at le
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ok _ _ _ cell) _) le

theorem bounded_text (bs : List UInt8) : Bounded 1 (text bs) := by
  unfold text
  split
  · exact bounded_row [_]
  · exact bounded_header _ _

end Compile.Sim.Image

theorem Ty.image_static_bound {τ : Ty} (st : τ.dynamic = false) (x : τ.denote) :
    Image.Bounded τ.size (τ.image x) := by
  rw [τ.image_static x st, ← Ty.length_encode τ x st]
  exact Image.bounded_row _

mutual
theorem Ty.image_bound : (τ : Ty) → (x : τ.denote) → Image.Bounded τ.size (τ.image x)
  | .uint _, x | .int _, x | .fixed _, x | .wide _, x | .address, x | .bool, x =>
    Ty.image_static_bound rfl x
  | .bytes, x | .string, x => Image.bounded_text x
  | .array _, _ => Image.bounded_header _ _
  | .tuple ts ns, xs => by
    cases h : Values.dynamic ts with
    | false => exact Ty.image_static_bound (τ := .tuple ts ns) h xs
    | true =>
      simp only [Ty.image, h, ↓reduceIte]
      exact Values.image_bound ts xs
  | .vector a n pos, xs => by
    cases h : a.dynamic with
    | false => exact Ty.image_static_bound (τ := .vector a n pos) h xs
    | true =>
      simp only [Ty.image, h, ↓reduceIte, Ty.size]
      simpa only [xs.2] using Image.bounded_many xs.1 a.image_bound
  | .sum ts ns label, x => by
    cases h : Values.dynamic ts with
    | false => exact Ty.image_static_bound (τ := .sum ts ns label) h x
    | true =>
      simp only [Ty.image, h, ↓reduceIte, Ty.size, Limbs.length_ofNat]
      refine Image.bounded_pair ?_ (Values.image_bound ts _)
      simpa only [Limbs.length_ofNat] using Image.bounded_row
        (Limbs.ofNat (Ty.tagWords ts.length) (Choice.index ts x))
theorem Values.image_bound :
    (ts : List Ty) → (xs : Values ts) → Image.Bounded (Values.size ts) (Values.image ts xs)
  | [], _ => Image.bounded_row []
  | t :: ts, (x, xs) => Image.bounded_pair (t.image_bound x) (Values.image_bound ts xs)
end

/-- The source can refer to a whole value here. A path into a dynamic
buffer is a physical location, inaccessible as a separate source field. -/
structure Shape.Direct (s : Shape) (path : List Step) (τ : Ty) : Prop where
  reaches : s.Reaches path τ
  owns : ∀ t, Slot.first t < τ.size → (τ.dynamic = false → t.1 = []) →
    s.Owns path τ (Slot.extend (s.trace path 0) t)

theorem Shape.Direct.cell {s : Shape} {path : List Step} {τ : Ty} (d : s.Direct path τ)
    {x : τ.denote} {t : Slot.Trace} {w : U256} (cell : τ.image x t w) :
    s.Owns path τ (Slot.extend (s.trace path 0) t) := by
  refine d.owns t (τ.image_bound x _ _ cell) fun st => ?_
  rw [τ.image_static x st] at cell
  exact cell.1

end Omegyu
