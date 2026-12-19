import Omegyu.Std.Data.Bitmap
import Omegyu.Logic.Simp

/-!
# Laws of the bitmap

The index splits without aliasing. One write changes exactly the
selected bit, even when a neighboring flag shares the same word.
Dynamic slot separation on chain is the usual layout assumption.

Mutations with a passing control:
* Shifting by seven fails `bucket_eval`. Keeping seven low bits fails
  `test_eval` and `put_eval`.
* Toggling instead of setting fails `put_eval`. Clearing the complement
  of the selected bit in `update` fails `bit_update`.
* Testing bit zero regardless of the index fails `get_run`. Writing
  the opposite flag fails `write_run`. An incorrect update breaks `write_flags`.
-/

namespace Omegyu.Std.Bitmap

open Dsl

def update (w i : U256) (bit : Bool) : U256 :=
  let mask : U256 := 1#256 <<< (i.toNat % 256)
  if bit then w ||| mask else w &&& ~~~mask

theorem bit_update (w i : U256) (bit : Bool) {j : Nat} (hj : j < 256) :
    (update w i bit).getLsbD j =
      if j = i.toNat % 256 then bit else w.getLsbD j := by
  have mask : (1#256 <<< (i.toNat % 256)).getLsbD j = decide (j = i.toNat % 256) := by
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  cases bit <;> simp only [update, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_not, mask, hj, decide_true] <;>
    by_cases h : j = i.toNat % 256 <;> simp [h]

theorem split_inj {i j : U256} (high : i >>> 8 = j >>> 8)
    (low : i.toNat % 256 = j.toNat % 256) : i = j := by
  apply BitVec.toNat_inj.mp
  have h := congrArg BitVec.toNat high
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  omega

private theorem low_byte (i : U256) : (i &&& 255#256).toNat = i.toNat % 256 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem low_bit (w : U256) : decide (w &&& 1 = 1) = w.getLsbD 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · intro h
    simpa using congrArg (fun x : U256 => x.getLsbD 0) h
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    by_cases hi : i = 0 <;> simp [BitVec.getLsbD_one, hi, h]

variable {c : Context} {word index : Expr Ty.denote .u256} {w i : U256}

theorem bucket_eval (idx : index.eval c = .ok i) :
    (bucket index).eval c = .ok (i >>> 8) := by
  simp only [bucket, evm_simp, idx]
  rfl

theorem test_eval (val : word.eval c = .ok w) (idx : index.eval c = .ok i) :
    (test word index).eval c = .ok (w.getLsbD (i.toNat % 256)) := by
  simp only [test, Expr.eq, offset, evm_simp, val, idx]
  change Except.ok (decide ((w >>> (i &&& 255#256).toNat) &&& 1 = 1)) = _
  rw [low_bit, BitVec.getLsbD_ushiftRight, Nat.add_zero, low_byte]

theorem put_eval (val : word.eval c = .ok w) (idx : index.eval c = .ok i) (bit : Bool) :
    (put word index bit).eval c = .ok (update w i bit) := by
  have h : (i &&& 255#256).toNat < 256 := by rw [low_byte]; omega
  cases bit <;> simp only [put, offset, evm_simp, val, idx, update, Bool.false_eq_true,
    ↓reduceIte] <;> rw [ite_eq_left h, low_byte]

variable {ι : Operand} {s : At Ty.denote} {path : List Step} {st : State} {ρ : Ty}

/-- The word and the flag observed at one resolved bitmap. -/
def wordAt (s : At Ty.denote) (path : List Step) (st : State) (i : U256) : U256 :=
  st.read s.region s.name (path ++ [.key [i >>> 8]]) .u256

def flag (s : At Ty.denote) (path : List Step) (st : State) (i : U256) : Bool :=
  (wordAt s path st i).getLsbD (i.toNat % 256)

def after (s : At Ty.denote) (path : List Step) (st : State) (i : U256) (bit : Bool) : State :=
  st.write s.region s.name (path ++ [.key [i >>> 8]]) .u256
    (update (wordAt s path st i) i bit)

theorem get_run (idx : index.eval c = .ok i)
    (cell : s.path.eval c = .ok path) (k : Expr Ty.denote .bool → Stmt Ty.denote ι ρ) :
    (s.get index ρ k).run c st =
      (k (.var (flag s path st i))).run c st := by
  have eval (x : U256) := test_eval (word := .var x) (w := x) (by rfl) idx
  simp only [At.get, flag, wordAt, evm_simp, cell, bucket_eval idx, eval]

theorem write_run (idx : index.eval c = .ok i)
    (cell : s.path.eval c = .ok path) (bit : Bool) (k : Unit → Stmt Ty.denote ι ρ) :
    (s.write index bit ρ k).run c st =
      (k ()).run c (after s path st i bit) := by
  have eval (x : U256) := put_eval (word := .var x) (w := x) (by rfl) idx
  simp only [At.write, after, wordAt, evm_simp, cell, bucket_eval idx, eval]

/-- After a write every index observes exactly its specified flag. -/
theorem write_flags (s : At Ty.denote) (path : List Step) (st : State)
    (i : U256) (bit : Bool) (j : U256) :
    flag s path (after s path st i bit) j = if j = i then bit else flag s path st j := by
  unfold flag after wordAt
  rw [State.read_write _ _ _ _ _ _ _ _ _ (by trivial)]
  by_cases high : j >>> 8 = i >>> 8
  · simp only [high, and_self, ↓reduceIte, bit_update _ _ _ (Nat.mod_lt _ (by decide : 0 < 256))]
    by_cases low : j.toNat % 256 = i.toNat % 256
    · rw [split_inj high low]
      simp
    · simp [low, show j ≠ i by rintro rfl; contradiction]
  · simp [high, show j ≠ i by rintro rfl; contradiction]

end Omegyu.Std.Bitmap
