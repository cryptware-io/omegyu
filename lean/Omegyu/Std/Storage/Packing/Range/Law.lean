import Omegyu.Std.Storage.Packing.Field.Law
import Omegyu.Std.Storage.Packing.Range

/-!
# Safety and minimality within a declaration order

The first available position is no later than any legal position for
that field. Induction gives the same bound for the entire record.
-/

namespace Omegyu.Std.Packing

theorem slots_le_iff (width count : Nat) : slots width ≤ count ↔ width ≤ count * 256 := by
  unfold slots
  omega

theorem Agree.restrict {w z : Words} {p q a b : Nat} (h : Agree w z p q)
    (lo : p ≤ a) (hi : b ≤ q) : Agree w z a b :=
  fun i x y => h i (Nat.le_trans lo x) (Nat.lt_of_lt_of_le y hi)

theorem Frame.extend {w z : Words} {p q a b : Nat} (h : Frame w z a b)
    (lo : p ≤ a) (hi : b ≤ q) : Frame w z p q :=
  fun i outside => h i (by omega)

theorem Frame.thenWrite {w z u : Words} {p q r : Nat} (first : Frame z w p q)
    (second : Frame u z q r) (lo : p ≤ q) (hi : q ≤ r) : Frame u w p r :=
  fun i outside => (second i (by omega)).trans (first i (by omega))

theorem Frame.before {w z : Words} {p q a : Nat} (h : Frame w z p q) :
    Agree w z a p := fun i _ hi => h i (.inl hi)

namespace Range

theorem le_start (p : Nat) (n : Fin 257) : p ≤ start p n := by
  unfold start
  split <;> omega

theorem le_stop (p : Nat) (n : Fin 257) : p ≤ stop p n :=
  Nat.le_trans (le_start p n) (Nat.le_add_right _ _)

theorem earliest {p q : Nat} {n : Fin 257} (order : p ≤ q) (valid : q % 256 + n.val ≤ 256) :
    start p n ≤ q := by
  unfold start
  split <;> omega

/-- Every legal ordered layout, including one with deliberate gaps. -/
inductive Ordered : Nat → List (Fin 257) → Nat → Prop where
  | nil {p end_} (room : p ≤ end_) : Ordered p [] end_
  | cons {p q n ns end_} (after : p ≤ q) (inside : q % 256 + n.val ≤ 256)
      (rest : Ordered (q + n.val) ns end_) : Ordered p (n :: ns) end_

theorem ordered (p : Nat) (ns : List (Fin 257)) : Ordered p ns (ns.foldl stop p) := by
  induction ns generalizing p with
  | nil => exact .nil (Nat.le_refl _)
  | cons n ns ih => exact .cons (le_start p n) (fits p n) (ih (stop p n))

theorem minimal {p e : Nat} {ns : List (Fin 257)} (h : Ordered p ns e) :
    ns.foldl stop p ≤ e := by
  suffices ∀ a, a ≤ p → ns.foldl stop a ≤ e from this p (Nat.le_refl _)
  induction h with
  | nil room => exact fun _ ha => Nat.le_trans ha room
  | cons after inside _ ih =>
    intro a ha
    exact ih _ (Nat.add_le_add_right (earliest (Nat.le_trans ha after) inside) _)

theorem bit_read (n : Fin 257) (p : Nat) (w : Words) {i : Nat} (hi : i < n.val) :
    (read n p w).getLsbD i = bit w (start p n + i) := by
  have := fits p n
  unfold read Field.read bit
  rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, BitVec.getLsbD_ushiftRight,
    show (start p n + i) / 256 = start p n / 256 by omega,
    show (start p n + i) % 256 = start p n % 256 + i by omega]
  rfl

theorem read_put (n : Fin 257) (p : Nat) (x : BitVec n.val) (w : Words) :
    read n p (put n p x w) = x := by
  simp only [read, put, ↓reduceIte, Field.read_put]

theorem frame (n : Fin 257) (p : Nat) (x : BitVec n.val) (w : Words) :
    Frame (put n p x w) w p (stop p n) := by
  intro i outside
  have := le_start p n
  unfold stop at outside
  unfold bit put
  split
  · rw [Field.bit_put _ _ _ (by omega), ite_eq_right]
    change ¬ (start p n % 256 ≤ i % 256 ∧ i % 256 < start p n % 256 + n.val)
    omega
  · rfl

theorem congr {n : Fin 257} {p : Nat} {w z : Words} (h : Agree w z p (stop p n)) :
    read n p w = read n p z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bit_read _ _ _ hi, bit_read _ _ _ hi]
  exact h _ (Nat.le_trans (le_start p n) (Nat.le_add_right _ _)) (Nat.add_lt_add_left hi _)

variable {c : Context} {w : Words} {es : Inputs Ty.denote}

theorem extract_eval (n : Fin 257) (p : Nat) (words : Represents c es w) :
    (extract n p es).eval c = .ok (read n p w) :=
  Field.extract_eval _ (words _)

theorem replace_eval {n : Fin 257} {e : Expr Ty.denote (.uint n)} {x : BitVec n.val}
    (p : Nat) (value : e.eval c = .ok x) (words : Represents c es w) :
    Represents c (replace p e es) (put n p x w) := by
  intro i
  unfold replace put
  split
  · exact Field.replace_eval _ (words i) value
  · exact words i

end Range
end Omegyu.Std.Packing
