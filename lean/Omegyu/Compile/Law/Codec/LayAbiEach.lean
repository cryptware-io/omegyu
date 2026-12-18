import Omegyu.Compile.Law.Codec.LayAbiLength

/-!
# The values of an array laid out, against their encoding

`each_iff`: dynamic values laid out one after the other as components of
a tuple (`Lay`), heads from word `h` and tails from word `T`, exactly when
the words hold their offsets (`Abi.offsets`) and then their encodings, as
the ABI writes an array's or a fixed array's values; given the same of each
value (`Lay` against `Enc`).
-/

namespace Omegyu.Compile.Codec

/-- A property of each member of a list with its index, split at its
first. -/
theorem forall_cons_iff {α : Type} {x : α} {xs : List α} (P : Nat → α → Prop) :
    (∀ i (lt : i < (x :: xs).length), P i (x :: xs)[i]) ↔
      P 0 x ∧ ∀ i (lt : i < xs.length), P (i + 1) xs[i] := by
  constructor
  · intro all
    exact ⟨all 0 (by simp), fun i lt => all (i + 1) (by simp; omega)⟩
  · rintro ⟨first, rest⟩ i lt
    cases i with
    | zero => exact first
    | succ i => exact rest i (by simp at lt; omega)

/-- Dynamic values laid out in turn, against their offsets and encodings. -/
theorem each_iff {W : Nat → U256} {stop limit : Nat} (a : Ty) (dyn : a.dynamic = true)
    (ih : ∀ (x : a.denote) (b h t : Nat), Lay W stop limit b a x h t ↔
      W (b + h) = BitVec.ofNat 256 t ∧ Enc W stop limit (b + t) a x)
    (b : Nat) : (xs : List a.denote) → (h T : Nat) →
    (((∀ i (lt : i < xs.length),
        Lay W stop limit b a xs[i] (32 * h + 32 * i) (32 * T + 32 * tailsBefore a xs i)) ∧
      b + 32 * T + 32 * tailsOf a xs ≤ stop) ↔
    (wordsFrom W (b + 32 * h) xs.length = Abi.offsets (xs.map a.abi) T ∧
      wordsFrom W (b + 32 * T) (xs.map a.abi).flatten.length = (xs.map a.abi).flatten ∧
      b + 32 * T + 32 * (xs.map a.abi).flatten.length ≤ stop ∧ ∀ x ∈ xs, Capped limit a x))
  | [], h, T => by simp [wordsFrom, Abi.offsets, tailsOf]
  | x :: xs, h, T => by
    have rest := each_iff a dyn ih b xs (h + 1) (T + (a.abi x).length)
    have tw := tailWords_dynamic dyn x
    have e1 : ∀ i, 32 * h + 32 * (i + 1) = 32 * (h + 1) + 32 * i := fun i => by omega
    have e2 : ∀ i, 32 * T + 32 * tailsBefore a (x :: xs) (i + 1) =
        32 * (T + (a.abi x).length) + 32 * tailsBefore a xs i := fun i => by
      rw [tailsBefore_cons, tw]
      omega
    rw [forall_cons_iff (fun i y => Lay W stop limit b a y (32 * h + 32 * i)
      (32 * T + 32 * tailsBefore a (x :: xs) i))]
    simp only [e1, e2, tailsBefore_zero, Nat.mul_zero, Nat.add_zero, tailsOf_cons, tw]
    rw [ih x b (32 * h) (32 * T)]
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append,
      Abi.offsets, List.mem_cons, forall_eq_or_imp]
    rw [wordsFrom_succ, List.cons.injEq,
      wordsFrom_append_iff _ _ _ _ _ _ rfl,
      show b + 32 * h + 32 = b + 32 * (h + 1) by omega,
      show b + 32 * T + 32 * (a.abi x).length = b + 32 * (T + (a.abi x).length) by omega]
    have rest' := rest
    unfold Enc
    constructor
    · rintro ⟨⟨⟨first, enc, ends, capped⟩, each⟩, bound⟩
      obtain ⟨heads, tails, bound', capped'⟩ := rest'.mp ⟨each, by omega⟩
      exact ⟨⟨first, heads⟩, ⟨enc, tails⟩, by omega, capped, capped'⟩
    · rintro ⟨⟨first, heads⟩, ⟨enc, tails⟩, bound, capped, capped'⟩
      obtain ⟨each, bound'⟩ := rest'.mpr ⟨heads, tails, by omega, capped'⟩
      exact ⟨⟨⟨first, enc, by omega, capped⟩, each⟩, by omega⟩

end Omegyu.Compile.Codec
