import Omegyu.Compile.Law.Lower.StorageText
import Omegyu.Compile.Law.Codec.SerialLeaf

/-!
# Arrays with a contiguous storage payload

Each static element occupies its source width in slots. Concatenating
the rows gives exactly the same live slots as indexing the elements.
The count is independent of this width, which can be zero.
-/

namespace Omegyu.Compile.Sim

namespace Image

theorem many_cons {α : Type} (size : Nat) (one : α → Image) (x : α) (xs : List α) :
    many size one (x :: xs) = pair (one x) size (many size one xs) := by
  funext t w
  apply propext
  constructor
  · rintro ⟨_ | i, hi, u, rfl, cell⟩
    · rw [Nat.zero_mul, Slot.shift_zero]
      exact .inl cell
    · refine .inr ⟨Slot.shift (i * size) u, ?_, i, Nat.lt_of_succ_lt_succ hi, u, rfl, cell⟩
      rw [Slot.shift_shift, Nat.succ_mul, Nat.add_comm]
  · rintro (cell | ⟨_, rfl, i, hi, u, rfl, cell⟩)
    · exact ⟨0, Nat.zero_lt_succ _, t, by rw [Nat.zero_mul, Slot.shift_zero], cell⟩
    · exact ⟨i + 1, Nat.succ_lt_succ hi, u,
        by rw [Slot.shift_shift, Nat.succ_mul, Nat.add_comm], cell⟩

theorem pair_row (xs ys : List U256) :
    pair (row xs) xs.length (row ys) = row (xs ++ ys) := by
  funext t w
  apply propext
  constructor
  · rintro (⟨empty, at_⟩ | ⟨⟨hs, j⟩, rfl, empty, at_⟩)
    · exact ⟨empty, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).choose, at_]⟩
    · change hs = [] at empty
      subst hs
      refine ⟨rfl, ?_⟩
      change (xs ++ ys)[xs.length + j]? = _
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact at_
  · obtain ⟨hs, i⟩ := t
    rintro ⟨empty, at_⟩
    change hs = [] at empty
    subst hs
    change (xs ++ ys)[i]? = _ at at_
    by_cases hi : i < xs.length
    · rw [List.getElem?_append_left hi] at at_
      exact .inl ⟨rfl, at_⟩
    · rw [List.getElem?_append_right (by omega)] at at_
      exact .inr ⟨([], i - xs.length), by simp [Slot.shift, Nat.add_sub_of_le (by omega :
        xs.length ≤ i)], rfl, at_⟩

variable {a : Ty}

theorem many_static (fixed : a.dynamic = false) (xs : List a.denote) :
    many a.size a.image xs = row (xs.flatMap a.encode) := by
  induction xs with
  | nil => funext t w; simp [many, row]
  | cons x xs ih =>
    rw [many_cons, a.image_static x fixed, ih, List.flatMap_cons, ← pair_row,
      Ty.length_encode _ _ fixed]

theorem length_static (fixed : a.dynamic = false) (xs : List a.denote) :
    (xs.flatMap a.encode).length = xs.length * a.size := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, Ty.length_encode a x fixed, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

end Image

namespace StorageArray

open LowerM
open Codec (Stable Does)

variable {S : Setting} {base : U256} {slot p n : Ir.Expr} {g : Lowering}
  {pre : Ir.Scope → Ir.Machine → Prop} {post : Lowering → Ir.Outcome → Prop}

/-- Computing the first slot can touch scratch only when the hash is
computed at runtime. Both branches supply the same address. -/
theorem first_slot (stable : Stable g.nextVar pre)
    (input : ∀ s m, pre s m → slot.eval S.c s.vars = base ∧ Heap S.c S.lo m ∧ 32 ≤ S.lo)
    {use : Ir.Expr → LowerM Ir.Code}
    (cont : ∀ first g₁, g.Le g₁ → Reads g₁.nextVar [first] →
      Sat (use first) g₁ fun code g₂ =>
        Does S.c code (fun s m' => ∃ m M, pre s m ∧ first.eval S.c s.vars = keccakWords [base] ∧
          (∀ i, S.floor ≤ i → m.memory i = M i) ∧ m' = {m with memory := M}) (post g₂)) :
    Sat (elements slot fun first => named first use) g fun code g' =>
      Does S.c code pre (post g') := by
  unfold elements
  split
  · next w =>
    refine (cont (.lit _) g (.refl _) (Reads.lit _ _)).mono fun _ _ run => run.weaken ?_
    intro s m hp
    have eq : w = base := (input _ _ hp).1
    refine ⟨m, m.memory, hp, ?_, fun _ _ => rfl, rfl⟩
    rw [keccakWords, wordBytes_cons, wordBytes_nil, ByteArray.append_empty, eq]
    rfl
  · refine Sat.bind (Sat.freshVar' (Sat.bind ((cont (.var g.nextVar) _ (le_fresh g)
      (Reads.var (Nat.lt_succ_self _))).mono fun code _ run => Sat.pure' ?_)))
    intro s m hp
    obtain ⟨key, heap, room⟩ := input _ _ hp
    rw [StorageHeader.run_hash (S := S) room heap key g.nextVar code]
    exact run _ _ ⟨m, _, stable s m _ _ (Nat.le_refl _) hp, by simp [Ir.Expr.eval, Ir.Vars.set],
      StorageHeader.scratch (Nat.le_trans room S.scratch_le_floor) base, rfl⟩

/-- A conditional in the emitter may enclose the common continuation. -/
theorem bind_branches (b : Prop) [Decidable b] (l r : LowerM Ir.Code)
    (k : Ir.Code → LowerM Ir.Code) :
    (if b then l >>= k else r >>= k) = ((if b then l else r) >>= k) := by
  split <;> rfl

variable {reading : Bool} {r : Region} {P : Nat} {a : Ty} {xs : List a.denote}

/-- A zero-width element needs no hash or loop. Otherwise the emitter
copies the whole row, advancing the slot and the pointer in lockstep. -/
theorem copy (fixed : a.dynamic = false) (rp : Reads g.nextVar [p])
    (stable : Stable g.nextVar pre)
    (input : ∀ s m, pre s m →
      slot.eval S.c s.vars = base ∧ Heap S.c S.lo m ∧ 32 ≤ S.lo ∧
      n.eval S.c s.vars = BitVec.ofNat 256 xs.length ∧ p.eval S.c s.vars = BitVec.ofNat 256 P ∧
      S.floor ≤ P ∧ P + 32 + 32 * a.size * xs.length ≤ m.heap ∧
      (if reading then (Image.many a.size a.image xs).Installed r (keccakWords [base]) m
      else wordsAt m.memory (P + 32) (xs.length * a.size) = xs.flatMap a.encode))
    {rest : LowerM Ir.Code}
    (after : ∀ g₁, g.Le g₁ → Sat rest g₁ fun code g₂ =>
      Does S.c code (fun s m' => ∃ m M, pre s m ∧ (∀ i, S.floor ≤ i → m.memory i = M i) ∧
        m' = StorageCopy.moved reading r (keccakWords [base]) P
          {m with memory := M} (xs.flatMap a.encode)) (post g₂)) :
    Sat (if a.size = 0 then rest else elements slot fun first => named first fun start =>
      repeated (times n a.size) [] (StorageCopy.turn reading r start p) (fun _ => rest)) g
        fun code g' => Does S.c code pre (post g') := by
  have len := Image.length_static fixed xs
  split
  · next zero =>
    have empty : xs.flatMap a.encode = [] := List.length_eq_zero_iff.mp (by simp [len, zero])
    refine (after g (.refl _)).mono fun _ _ run => run.weaken ?_
    intro s m hp
    refine ⟨m, m.memory, hp, fun _ _ => rfl, ?_⟩
    rw [empty]
    cases reading <;> rfl
  · refine first_slot (base := base) stable (fun s m hp => ?_) fun first g₁ le₁ rf => ?_
    · obtain ⟨key, heap, room, _⟩ := input s m hp
      exact ⟨key, heap, room⟩
    refine StorageCopy.copy (reading := reading) (r := r) (P := P)
      (base := keccakWords [base]) (ws := xs.flatMap a.encode) rf (rp.mono le₁.vars) ?_ ?_
    · rintro s _ ⟨m, M, hp, hashed, agree, rfl⟩
      obtain ⟨_, heap, _, count, ptr, low, bound, source⟩ := input s m hp
      have high := heap.high
      rw [Nat.mul_assoc, Nat.mul_comm a.size] at bound
      rw [Image.many_static fixed] at source
      refine ⟨?_, hashed, ptr, fun cl found => Nat.le_trans (S.cells_le_floor cl found) low,
        by rw [len]; omega, ?_⟩
      · rw [len]
        exact Codec.times_bounded_product _ _ _ _ _ count (by omega)
      rw [len]
      cases reading
      · simp only [Bool.false_eq_true, ↓reduceIte] at source ⊢
        rw [← wordsAt_congr agree (by omega)]
        exact source
      · simp only [↓reduceIte] at source ⊢
        intro t w cell
        cases r <;> exact source t w cell
    · intro g₂ le₂
      refine (after _ (le₁.trans le₂)).mono fun _ _ run => run.weaken ?_
      rintro s _ ⟨_, ⟨m, M, hp, _, agree, rfl⟩, rfl⟩
      exact ⟨m, M, hp, agree, rfl⟩

end StorageArray
end Omegyu.Compile.Sim
