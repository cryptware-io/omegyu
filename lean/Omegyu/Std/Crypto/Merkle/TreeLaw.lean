import Omegyu.Std.Crypto.Merkle.Tree

/-!
# Merkle construction laws

The indexed witness certifies the recovered root. These laws cover leaf
replacement, canonical sparse proofs and incremental peak construction.
-/

namespace Omegyu.Std.Merkle

variable {join : Join} {h : Nat}

theorem Binary.proof_sound (t : Binary join) (leaf : U256) (path : List U256)
    (found : t.prove? leaf = some path) :
    path.foldl (sortPair join) leaf = t.root := by
  rw [← rebuild_zero _ _ 0]
  exact t.valid leaf path found

theorem Inclusion.verified {index root : U256} (p : Inclusion join h index root) :
    Perfect.verify h index p.leaf root p.siblings join = true := by
  simp [Perfect.verify, p.inside, p.size, p.sound]

theorem Perfect.can_prove (t : Perfect h join) (i : U256) :
    (t.prove? i).isSome = true ↔ i.toNat < 2^h := by
  unfold prove?
  split <;> simp [*]

theorem Perfect.can_replace (t : Perfect h join) (i value : U256) :
    (t.replace? i value).isSome = true ↔ i.toNat < 2^h := by
  unfold replace?
  split <;> simp [*]

theorem Perfect.children_fork (l r : Perfect h join) :
    (l.fork r).children = (l, r) := rfl

private theorem replaced (t : Perfect h join) (index value : U256) (path : List U256) :
    ((t.replacePath index value).descend index path).1 = value := by
  induction h generalizing path with
  | zero => rfl
  | succ h ih =>
    rw [Perfect.replacePath]
    dsimp only
    split
    · next high =>
      rw [Perfect.descend, Perfect.children_fork]
      simp only [high, ite_true]
      apply ih
    · next low =>
      rw [Perfect.descend, Perfect.children_fork]
      simp only [low]
      apply ih

theorem Perfect.replace_leaf (t : Perfect h join) (index value : U256)
    (inside : index.toNat < 2^h) :
    ((t.replace index value inside).prove index inside).leaf = value :=
  replaced t index value []

namespace Sparse

theorem roundtrip (join : Join) (vacant : U256) (xs : List U256) :
    (compress join vacant xs).1 < 2^xs.length ∧
    expand join vacant xs.length (compress join vacant xs).1 (compress join vacant xs).2 =
      some xs := by
  induction xs generalizing vacant with
  | nil => simp [compress, expand]
  | cons a xs ih =>
    specialize ih (join vacant vacant)
    obtain ⟨small, recovers⟩ := ih
    rw [List.length_cons, Nat.pow_succ, compress]
    by_cases eq : a = vacant
    · subst a
      simp [expand, recovers]
      omega
    · simp [eq, expand, guard, Nat.add_mod, Nat.add_div, recovers]
      omega

theorem decode_encode (join : Join) (xs : List U256) (height : Height)
    (size : xs.length = height.val) :
    (encode join xs).decode height join = some xs := by
  obtain ⟨small, correct⟩ := roundtrip join 0 xs
  have fits : (compress join 0 xs).1 < 2^256 :=
    Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [encode, Proof.decode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, ← size, correct]

theorem set_proof {height : Height} (t : Sparse height join) (key : U256)
    (value : Option U256) (within : key.toNat < 2^height.val) :
    ∃ next p, t.set? key value = some next ∧ next.prove? key = some p ∧
      verifyProof next.root key value p height join = true := by
  let next := t.tree.replace key (value.elim 0 (entryHash key)) within
  let opening := next.prove key within
  refine ⟨⟨next⟩, encode join opening.siblings, ?_, ?_, ?_⟩
  · simp [set?, Perfect.replace?, within, next]
  · simp [prove?, Perfect.prove?, within, opening]
  unfold verifyProof
  rw [decode_encode _ _ _ opening.size]
  have leaf : opening.leaf = value.elim 0 (entryHash key) :=
    Perfect.replace_leaf t.tree _ _ within
  have valid := opening.sound
  rw [leaf] at valid
  simp only [within, decide_true, Bool.true_and, Option.any_some, valid]
  exact beq_self_eq_true next.root

end Sparse

namespace MountainRange

theorem Forest.push_units (f : Forest join h) (t : Perfect h join) :
    (f.push t).units = f.units + 1 := by
  induction f with
  | empty => rfl
  | skip higher => rfl
  | peak left higher ih =>
    rw [push, units, ih, units]
    omega

theorem append_size (t u : MountainRange join) (leaf : U256)
    (appended : t.append? leaf = some u) : u.size = t.size + 1 := by
  simp only [append?, Forest.push_units] at appended
  split at appended
  · cases appended
    exact Forest.push_units _ _
  · contradiction

theorem Forest.roots_length (f : Forest join h) :
    f.roots.length = peakCount f.units := by
  induction f with
  | empty => simp [roots, units, peakCount]
  | skip higher ih =>
    rw [roots, units, ih, peakCount.eq_def (2 * _)]
    split
    · next eq => rw [show higher.units = 0 by omega, peakCount]; rfl
    · rw [show 2*higher.units % 2 = 0 by omega, show 2*higher.units / 2 = higher.units by omega]
      simp
  | peak t higher ih =>
    rw [roots, units, List.length_cons, ih, peakCount.eq_def (2 * _ + 1), ite_eq_right (by omega),
      show (2*higher.units+1)%2 = 1 by omega, show (2*higher.units+1)/2 = higher.units by omega]
    omega

theorem bag_left (join : Join) (peaks : List U256) (x : U256) :
    bag join peaks (some x) = some (peaks.foldl (fun r l => join l r) x) := by
  induction peaks generalizing x with
  | nil => rfl
  | cons p ps ih => exact ih (join p x)

private theorem find_peak (f : Forest join h) (count : Nat) (index : U256)
    (size : count / 2^h = f.units) (fits : count < 2^256)
    (inside : index.toNat < count) (pos : index.toNat / 2^h < f.units)
    (right : Option U256) (lower : right.isSome = decide (count % 2^h ≠ 0)) :
    ∃ p, f.openAt index (index.toNat / 2^h) right = some p ∧ p.valid count index ∧
      (bag join f.roots right).map (commitment count) = some (p.recover count index join) := by
  induction f generalizing right with
  | empty => simp [Forest.units] at pos
  | @skip h higher ih =>
    rw [Forest.units] at size pos
    rw [Forest.openAt, Forest.roots, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    apply ih _ _ right
    · rw [Nat.pow_succ, Nat.mod_mul, size, show 2*higher.units % 2 = 0 by omega]
      simpa using lower
    · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, size]
      omega
    · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      omega
  | @peak h t higher ih =>
    rw [Forest.units] at size pos
    rw [Forest.openAt, Forest.roots]
    split
    · next hit =>
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [Proof.valid, Opening.size, size, Forest.roots_length,
          show (2*higher.units+1)/2 = higher.units by omega]
        exact ⟨inside, fits, by omega, by omega, lower, trivial⟩
      · unfold Proof.recover
        rw [(t.path index).sound]
        change (bag join higher.roots (some (addPeak join right t.root))).map _ = _
        rw [bag_left]
        rfl
    · next miss =>
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      apply ih _ _ (some (addPeak join right t.root))
      · rw [Nat.pow_succ, Nat.mod_mul, size, show (2*higher.units+1)%2 = 1 by omega]
        simp
      · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, size]
        omega
      · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        omega

/-- Every in-range leaf has a proof of the committed root and size. -/
theorem inclusion (t : MountainRange join) (index : U256) (inside : index.toNat < t.size) :
    ∃ root p, t.root? = some root ∧ t.prove? index = some p ∧
      p.verify t.size index root join = true := by
  obtain ⟨p, found, valid, root⟩ := find_peak t.forest t.size index (by simp [size])
    t.fits inside (by simpa [size] using inside) none (by simp [Nat.mod_one])
  refine ⟨_, p, root, ?_, ?_⟩
  · simpa [prove?, inside] using found
  · simp [Proof.verify, valid]

end MountainRange

end Omegyu.Std.Merkle
