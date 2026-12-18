import Omegyu.Compile.Law.Codec.Serial
import Omegyu.Compile.Law.Codec.ReturnSize

/-!
# Address space for hash inputs

Both serializations are bounded by the ABI payload. Each occurrence
of a pointer is counted separately, even when several values share it.
The mapping slot, when present, needs one more word after the payload.
Ignoring the original heap or excluding the slot from the bound broke
`serial_fits` in isolated copies. The unchanged copy checked.
-/

namespace Omegyu.Compile.Codec

open Sim

def serialSize (τ : Ty) : Nat := if τ.dynamic then τ.tailBound else τ.size

theorem serial_static_size {a : Ty} (static : a.dynamic = false)
    (counted : Bool) (x : a.denote) : (serialWords counted a x).length = a.size := by
  rw [serialWords, inPlace_static a static, ite_self, Ty.length_encode _ _ static]

theorem serial_list_size {a : Ty} (xs : List a.denote) {counted : Bool} {bound : Nat}
    (each : ∀ i (lt : i < xs.length), (serialWords counted a xs[i]).length ≤ bound) :
    (xs.flatMap (serialWords counted a)).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun i lt => each (i + 1) (by simpa)) (each 0 (by simp))

mutual
theorem serial_size {M : Ir.Memory} {lo heap : Nat} (counted : Bool) :
    (τ : Ty) → (v : τ.denote) → (ws : List U256) → Leaves M lo heap τ v ws →
      (serialWords counted τ v).length ≤ serialSize τ
  | .bytes, x, _, ⟨_, _, text⟩ | .string, x, _, ⟨_, _, text⟩ => by
    have bound := text_bound text
    unfold chunks at bound
    cases counted <;> simp [serialSize, serialWords, Ty.dynamic, Ty.tailBound, Ty.encode, Ty.inPlace]
      <;> omega
  | .array a, xs, _, ⟨_, _, _, top, high, _, each⟩ => by
    have len : (serialWords counted (.array a) xs).length ≤
        1 + (xs.flatMap (serialWords counted a)).length := by
      cases counted <;> simp [serialWords, Ty.encode, Ty.inPlace, Nat.add_comm]
    apply Nat.le_trans len
    rw [Nat.mul_assoc] at top
    simp only [serialSize, Ty.dynamic, ↓reduceIte, Ty.tailBound]
    cases dyn : a.dynamic
    · have limit := serial_list_size xs (counted := counted) (bound := a.size)
        (fun _ _ => Nat.le_of_eq (serial_static_size dyn _ _))
      rw [Nat.mul_comm xs.length] at limit
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · have count := Nat.le_mul_of_pos_left xs.length (Ty.size_pos a dyn)
      have limit := serial_list_size xs (counted := counted) (bound := a.tailBound) fun i lt => by
        simpa only [serialSize, dyn, ↓reduceIte] using serial_size counted a xs[i] _ (each i lt)
      simp only [↓reduceIte]
      exact Nat.add_le_add_left (Nat.le_trans limit (Nat.mul_le_mul
        (show xs.length ≤ 2 ^ 59 - 2 by omega) (Nat.le_add_left _ _))) _
  | .vector a n p, xs, _, ⟨_, each⟩ => by
    cases dyn : a.dynamic
    · have fixed : (Ty.vector a n p).dynamic = false := dyn
      rw [serial_static_size fixed, serialSize, fixed]
      exact Nat.le_refl _
    · have limit := serial_list_size xs.1 (counted := counted) (bound := a.tailBound) fun i lt => by
        simpa only [serialSize, dyn, ↓reduceIte] using serial_size counted a xs.1[i] _ (each i lt)
      rw [xs.2] at limit
      have h := Nat.le_trans limit (Nat.mul_le_mul_left n (Nat.le_add_left a.tailBound 1))
      cases counted <;> simpa [serialWords, Ty.inPlace, Ty.encode, serialSize,
        Ty.dynamic, Ty.tailBound, dyn] using h
  | .tuple τs ns, xs, ws, held => by
    cases dyn : Values.dynamic τs
    · have fixed : (Ty.tuple τs ns).dynamic = false := dyn
      rw [serial_static_size fixed, serialSize, fixed]
      exact Nat.le_refl _
    · simpa only [serialWords, Ty.encode, Ty.inPlace, serialSize, Ty.dynamic, Ty.tailBound,
        dyn, ↓reduceIte] using serials_size counted τs xs ws held
  | .sum τs ns l, x, ws, ⟨⟨_, few⟩, held⟩ => by
    cases dyn : Values.dynamic τs
    · have fixed : (Ty.sum τs ns l).dynamic = false := dyn
      rw [serial_static_size fixed, serialSize, fixed]
      exact Nat.le_refl _
    · have h := serials_size counted τs (Choice.spread τs x) ws.tail held
      cases counted <;> simp only [serialWords, Ty.encode, Ty.inPlace, serialSize, Ty.dynamic,
        Ty.tailBound, dyn, ↓reduceIte, Bool.false_eq_true, Ty.tagWords_one few,
        Limbs.ofNat_one, List.singleton_append, List.length_cons] at h ⊢ <;> omega
  | .uint _, _, _, _ | .int _, _, _, _ | .address, _, _, _ | .bool, _, _, _
  | .fixed _, _, _, _ | .wide _, _, _, _ => Nat.le_of_eq (serial_static_size rfl _ _)

theorem serials_size {M : Ir.Memory} {lo heap : Nat} (counted : Bool) :
    (τs : List Ty) → (xs : Values τs) → (ws : List U256) → LeavesAll M lo heap τs xs ws →
      (if counted then Values.words τs xs else Values.inPlace τs xs).length ≤
        Values.headSize τs + Values.tailBound τs
  | [], _, _, _ => by simp [Values.words, Values.inPlace, Values.headSize, Values.tailBound]
  | τ :: τs, (x, xs), _, ⟨first, rest⟩ => by
    have one := serial_size counted τ x _ first
    have more := serials_size counted τs xs _ rest
    have limit : serialSize τ ≤ τ.headSize + τ.tailBound := by
      unfold serialSize Ty.headSize
      split <;> omega
    cases counted <;> simp only [serialWords, Values.words, Values.inPlace, headSize_cons,
      Values.tailBound, Bool.false_eq_true, ↓reduceIte, List.length_append] at one more ⊢ <;> omega
end

theorem serial_fits {M : Ir.Memory} {lo heap : Nat} {τ : Ty} {x : τ.denote}
    {ls : List U256} {extra : Nat} (counted : Bool) (dyn : τ.dynamic = true)
    (room : τ.hashFits extra = true) (held : Leaves M lo heap τ x ls) (high : heap < 2 ^ 64) :
    heap + 32 * ((serialWords counted τ x).length + extra) < 2 ^ 256 := by
  have len := serial_size counted τ x _ held
  simp only [Ty.hashFits, serialSize, dyn, Bool.not_true, Bool.false_or, decide_eq_true_eq,
    ↓reduceIte] at room len
  omega

end Omegyu.Compile.Codec
