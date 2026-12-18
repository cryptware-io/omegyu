import Omegyu.Std.Storage.Packing.Request
import Omegyu.Std.Storage.Packing.Layout

/-!
# Least extent of nested ordered layouts

Space is measured against legal placements of the source leaves, including
placements that leave unused gaps. The lower bound allows the alternatives
of a sum to choose their positions independently after the discriminator.
The upper bound uses the same cursor as the verified read and write codec.
-/

namespace Omegyu.Std.Packing

namespace Request

variable {p q e : Nat} {r s : Request} {f g : Nat → Nat}

theorem Fits.earlier (h : r.Fits p e) (before : q ≤ p) : r.Fits q e := by
  induction r generalizing e with
  | empty => exact Nat.le_trans before h
  | scalar n =>
    obtain ⟨start, lo, valid⟩ := h
    exact ⟨start, Nat.le_trans before lo, valid⟩
  | tag count =>
    obtain ⟨n, room, start, lo, valid⟩ := h
    exact ⟨n, room, start, Nat.le_trans before lo, valid⟩
  | seq _ _ left _ =>
    obtain ⟨mid, a, b⟩ := h
    exact ⟨mid, left a, b⟩
  | overlay _ _ left right => exact ⟨left h.1, right h.2⟩

theorem Tight.monotone (h : r.Tight f) (before : p ≤ q) : f p ≤ f q :=
  (h _ _).mp (((h _ _).mpr (Nat.le_refl _)).earlier before)

theorem Tight.empty : Tight .empty id := fun _ _ => Iff.rfl

theorem Tight.scalar (n : Fin 257) : Tight (.scalar n) (fun p => Range.stop p n) := by
  intro p e
  constructor
  · rintro ⟨q, lo, inside, hi⟩
    exact Nat.le_trans (Nat.add_le_add_right (Range.earliest lo inside) _) hi
  · intro hi
    exact ⟨_, Range.le_start p n, Range.fits p n, hi⟩

theorem Tight.tag (count : Nat) (small : tagWidth count < 257) :
    Tight (.tag count) (fun p => Range.stop p ⟨tagWidth count, small⟩) := by
  intro p e
  let n : Fin 257 := ⟨tagWidth count, small⟩
  constructor
  · rintro ⟨width, enough, q, lo, inside, hi⟩
    have le : n.val ≤ width.val := (tagWidth_le_iff _ _).mpr enough
    exact (Tight.scalar n p e).mp ⟨q, lo, by omega, by omega⟩
  · intro hi
    exact ⟨n, (tagWidth_le_iff count _).mp (Nat.le_refl _), (Tight.scalar n p e).mpr hi⟩

theorem Tight.seq (a : r.Tight f) (b : s.Tight g) :
    Tight (.seq r s) (fun p => g (f p)) := by
  intro p e
  constructor
  · rintro ⟨mid, left, right⟩
    exact Nat.le_trans (b.monotone ((a p mid).mp left)) ((b mid e).mp right)
  · intro hi
    exact ⟨f p, (a p _).mpr (Nat.le_refl _), (b _ _).mpr hi⟩

theorem Tight.overlay (a : r.Tight f) (b : s.Tight g) :
    Tight (.overlay r s) (fun p => max (f p) (g p)) := by
  intro p e
  rw [Fits, a p e, b p e, Nat.max_le]

private theorem within_shift (w : Fin 257) (n : Nat) :
    Within w (p + n * 256) (e + n * 256) ↔ Within w p e := by
  constructor
  · rintro ⟨q, h, fits, room⟩
    refine ⟨q - n * 256, by omega, ?_, by omega⟩
    rw [← Nat.add_mul_mod_self_right _ n, Nat.sub_add_cancel (by omega)]
    exact fits
  · rintro ⟨q, h, fits, room⟩
    exact ⟨q + n * 256, by omega, by rwa [Nat.add_mul_mod_self_right], by omega⟩

theorem Fits.advance (h : r.Fits p e) : p ≤ e := by
  induction r generalizing p e with
  | empty => exact h
  | scalar => obtain ⟨_, _, _, _⟩ := h; omega
  | tag => obtain ⟨_, _, _, _, _, _⟩ := h; omega
  | seq _ _ l r =>
    obtain ⟨_, a, b⟩ := h
    exact Nat.le_trans (l a) (r b)
  | overlay _ _ l => exact l h.1

/-- Whole-word translation preserves all legal layouts, including layouts
with gaps and alternatives using different positions in the same payload. -/
theorem fits_shift (r : Request) (p e n : Nat) :
    r.Fits (p + n * 256) (e + n * 256) ↔ r.Fits p e := by
  induction r generalizing p e with
  | empty => simp only [Fits, Nat.add_le_add_iff_right]
  | scalar w => exact within_shift w n
  | tag => simp only [Fits, within_shift]
  | overlay _ _ l r => simp only [Fits, l, r]
  | seq _ _ l r =>
    constructor
    · rintro ⟨q, a, b⟩
      have lo := a.advance
      refine ⟨q - n * 256, (l _ _).mp ?_, (r _ _).mp ?_⟩
      · rwa [Nat.sub_add_cancel (by omega)]
      · rwa [Nat.sub_add_cancel (by omega)]
    · rintro ⟨q, a, b⟩
      exact ⟨q + n * 256, (l _ _).mpr a, (r _ _).mpr b⟩

theorem Tight.shift {stop : Nat → Nat} (h : r.Tight stop) (p n : Nat) :
    stop (p + n * 256) = stop p + n * 256 := by
  have eq (e : Nat) := r.fits_shift p e n
  simp only [h _ _] at eq
  have lo := ((h (p + n * 256) _).mpr (Nat.le_refl _)).advance
  have hi := (eq _).mpr (Nat.le_refl _)
  have back := (eq (stop (p + n * 256) - n * 256)).mp (by omega)
  omega

end Request

variable {ts : List Ty} {rs : List Request} {t : Ty} {r : Request}

/-- The same fields can describe either the members of a product or the
payloads of a sum. A checked narrow child uses its storage width. -/
structure Fields.Tight (fs : Fields ts) (rs : List Request) : Prop where
  length : rs.length = ts.length
  sequence : (Request.sequence rs).Tight fs.stop
  alternatives : (Request.alternatives rs).Tight fs.largest

namespace Fields.Tight

theorem nil : Tight .nil [] := ⟨rfl, Request.Tight.empty, Request.Tight.empty⟩

theorem cons {f : Format t} {fs : Fields ts} (head : r.Tight f.stop) (tail : fs.Tight rs) :
    Tight (.cons f fs) (r :: rs) :=
  ⟨congrArg Nat.succ tail.length, head.seq tail.sequence, head.overlay tail.alternatives⟩

theorem repeated {f : Format t} (h : r.Tight f.stop) (n : Nat) :
    (Vector.fields f n).Tight (List.replicate n r) := by
  induction n with
  | zero => exact nil
  | succ n ih => exact cons h ih

theorem sum {fs : Fields ts} (h : fs.Tight rs) (names : List String) (label : String) :
    (Request.sum rs).Tight (fs.sum names label).stop := by
  unfold Request.sum Fields.sum
  rw [h.length]
  by_cases ne : ts ≠ []
  · rw [dite_eq_left ne]
    have pos : ts.length ≠ 0 := fun zero => ne (List.length_eq_zero_iff.mp zero)
    by_cases small : tagWidth ts.length < 257
    · have size := (tagWidth_le_iff ts.length 256).mp (by omega)
      rw [dite_eq_left small, ite_eq_right (by omega)]
      exact (Request.Tight.tag ts.length small).seq h.alternatives
    · have size : 2 ^ 256 < ts.length :=
        Nat.lt_of_not_ge fun le => small (Nat.lt_succ_of_le ((tagWidth_le_iff _ _).mpr le))
      rw [dite_eq_right small, ite_eq_left (.inr size)]
      exact Request.Tight.empty
  · have he : ts = [] := Classical.byContradiction ne
    rw [dite_eq_right ne, ite_eq_left (.inl (by rw [he]; rfl))]
    exact Request.Tight.empty

end Fields.Tight

mutual
theorem layout_tight : (t : Ty) → (Request.ofType t).Tight (layout t).stop
  | .uint n | .int n => Request.Tight.scalar n
  | .bool => Request.Tight.scalar 1
  | .address => Request.Tight.scalar 160
  | .fixed n => Request.Tight.scalar (Ty.fixedBits n)
  | .tuple ts _ => (layouts_tight ts).sequence
  | .sum ts ns l => (layouts_tight ts).sum ns l
  | .bytes | .string | .wide _ | .array _ => Request.Tight.empty
  | .vector t n pos => by
    rw [Request.ofType, layout]
    by_cases small : n ≤ 2 ^ 256
    · rw [dite_eq_left small, ite_eq_left small]
      exact (Fields.Tight.repeated (layout_tight t) n).sequence
    · rw [dite_eq_right small, ite_eq_right small]
      exact Request.Tight.empty

theorem layouts_tight : (ts : List Ty) → (layouts ts).Tight (Request.ofTypes ts)
  | [] => .nil
  | t :: ts => .cons (layout_tight t) (layouts_tight ts)
end

/-- Exact slot budget when the typed side components are kept. The budget
may reserve any number of complete words for the inline leaves. -/
theorem Format.storage_le_iff {f : Format t} (h : r.Tight f.stop) (n : Nat) :
    f.storage.size ≤ n ↔
      ∃ k, k + f.side.size ≤ n ∧ r.Fits 0 (k * 256) := by
  rw [Format.storage, f.image.size, f.block.size]
  constructor
  · intro bound
    exact ⟨_, bound, (h _ _).mpr ((slots_le_iff _ _).mp (Nat.le_refl _))⟩
  · rintro ⟨k, room, fits⟩
    exact Nat.le_trans (Nat.add_le_add_right ((slots_le_iff _ k).mpr ((h _ _).mp fits)) _) room

theorem layout_storage_le_iff (t : Ty) (n : Nat) :
    (layout t).storage.size ≤ n ↔
      ∃ k, k + (layout t).side.size ≤ n ∧ (Request.ofType t).Fits 0 (k * 256) :=
  Format.storage_le_iff (layout_tight t) n

end Omegyu.Std.Packing
