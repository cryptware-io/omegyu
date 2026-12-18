import Omegyu.Compile.Law.Codec.Leaf

/-!
# Which words encode a static value

The decoder checks the words of a static value in two passes: each leaf as
it is read (`leafOk`, `validated`), then each sum in it (`canonOk`, what
`canonical` checks: the tag an index of the alternatives, every other
alternative zeros).  `valid`: for a static, small type, words of its size
pass both exactly when they are the words of a value (`Ty.encode`), which
is how `Values.decode` reads a static value.
-/

namespace Omegyu.Compile.Codec

/-- Whether words are all zero. -/
def zeros (ws : List U256) : Bool := ws.all (· == 0)

/-- What `ownCheck.alternatives` checks of a sum whose tag is `t`: from the
`j`th alternative on, each one but the `t`th has words of zeros. -/
def altsOk (t : Nat) : Nat → List Ty → List U256 → Bool
  | _, [], _ => true
  | j, τ :: τs, ws => (zeros (ws.take τ.size) || t == j) && altsOk t (j + 1) τs (ws.drop τ.size)

/-- `check` of each of `n` chunks of `size` words, as `eachChunk` applies a
check. -/
def chunksOk (check : List U256 → Bool) (size : Nat) : Nat → List U256 → Bool
  | 0, _ => true
  | n + 1, ws => check (ws.take size) && chunksOk check size n (ws.drop size)

mutual
/-- What `canonical` checks of the words of a value: in each sum, the tag
the index of an alternative and every other alternative zeros. -/
def canonOk : Ty → List U256 → Bool
  | .tuple τs _, ws => canonAll τs ws
  | .vector a n _, ws => chunksOk (canonOk a) a.size n ws
  | .sum _ _ _, [] => true
  | .sum τs _ _, tag :: ws =>
    decide (tag.toNat ≤ τs.length - 1) && altsOk tag.toNat 0 τs ws && canonAll τs ws
  | .uint _, _ | .int _, _ | .address, _ | .bool, _ | .fixed _, _ | .bytes, _ | .string, _
  | .array _, _ | .wide _, _ => true
/-- `canonOk` of the members of a tuple. -/
def canonAll : List Ty → List U256 → Bool
  | [], _ => true
  | τ :: τs, ws => canonOk τ (ws.take τ.size) && canonAll τs (ws.drop τ.size)
end

/-- Words of a type's size pass the decoder's checks exactly when they
encode a value. -/
def Valid (τ : Ty) : Prop :=
  ∀ ws : List U256, ws.length = τ.size →
    ((leavesOk (leaves τ) ws && canonOk τ ws) = true ↔ ∃ v, ws = τ.encode v)

/-- `Valid` for the members of a tuple. -/
def ValidAll (τs : List Ty) : Prop :=
  ∀ ws : List U256, ws.length = Values.size τs →
    ((leavesOk (leavesAll τs) ws && canonAll τs ws) = true ↔ ∃ vs, ws = Values.words τs vs)

theorem leavesOk_append : (xs ys : List Ty) → (ws : List U256) → xs.length ≤ ws.length →
    leavesOk (xs ++ ys) ws = (leavesOk xs (ws.take xs.length) && leavesOk ys (ws.drop xs.length))
  | [], ys, ws, _ => by simp [leavesOk]
  | _ :: _, _, [], le => by simp at le
  | x :: xs, ys, w :: ws, le => by
    simp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
      leavesOk_cons, leavesOk_append xs ys ws (by simp at le; omega), Bool.and_assoc]

theorem zeros_iff (ws : List U256) : zeros ws = true ↔ ws = List.replicate ws.length 0 := by
  rw [List.eq_replicate_iff]
  simp [zeros]

theorem take_append_of {xs ys ws : List U256} (h : ws = xs ++ ys) :
    ws.take xs.length = xs ∧ ws.drop xs.length = ys := by
  subst h; simp

/-- Words of the size of a value and the ones after them pass the checks of
a value and the ones after it exactly when each part does. -/
theorem split_valid {τ : Ty} {β : Type} {enc : β → List U256} {ws : List U256}
    (static : τ.dynamic = false) (head : Valid τ) {rest : List U256 → Prop}
    (len : τ.size ≤ ws.length) (tail : rest (ws.drop τ.size) ↔ ∃ xs, ws.drop τ.size = enc xs) :
    ((leavesOk (leaves τ) (ws.take τ.size) && canonOk τ (ws.take τ.size)) = true ∧
        rest (ws.drop τ.size)) ↔
      ∃ x xs, ws = τ.encode x ++ enc xs := by
  constructor
  · rintro ⟨first, after⟩
    obtain ⟨x, hx⟩ := (head _ (by simp; omega)).mp first
    obtain ⟨xs, hxs⟩ := tail.mp after
    exact ⟨x, xs, by rw [← List.take_append_drop τ.size ws, hx, hxs]⟩
  · rintro ⟨x, xs, e⟩
    have lx := Ty.length_encode τ x static
    have ⟨t, d⟩ := take_append_of e
    rw [lx] at t d
    exact ⟨(head _ (by rw [t, lx])).mpr ⟨x, t⟩, tail.mpr ⟨xs, d⟩⟩

theorem validAll_cons {τ : Ty} {τs : List Ty} (static : τ.dynamic = false)
    (small : τ.small = true) (head : Valid τ) (rest : ValidAll τs) : ValidAll (τ :: τs) := by
  intro ws len
  have lenτ := length_leaves τ small
  have size : τ.size ≤ ws.length := by simp only [Values.size] at len; omega
  show (leavesOk (leaves τ ++ leavesAll τs) ws &&
      (canonOk τ (ws.take τ.size) && canonAll τs (ws.drop τ.size))) = true ↔
    ∃ vs : τ.denote × Values τs, ws = τ.encode vs.1 ++ Values.words τs vs.2
  rw [leavesOk_append _ _ _ (by rw [lenτ]; exact size), lenτ]
  have each := split_valid (enc := Values.words τs) static head
    (rest := fun ws => (leavesOk (leavesAll τs) ws && canonAll τs ws) = true) size
    (rest _ (by simp only [Values.size] at len; simp; omega))
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨x, xs, e⟩ := each.mp ⟨by simp [h.1.1, h.2.1], by simp [h.1.2, h.2.2]⟩
    exact ⟨(x, xs), e⟩
  · rintro ⟨⟨x, xs⟩, e⟩
    have ⟨first, after⟩ := each.mpr ⟨x, xs, e⟩
    simp only [Bool.and_eq_true] at first after ⊢
    exact ⟨⟨first.1, after.1⟩, first.2, after.2⟩

theorem validAll_nil : ValidAll [] := by
  intro ws len
  have : ws = [] := List.eq_nil_of_length_eq_zero len
  subst this
  exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩

theorem static_cons {τ : Ty} {τs : List Ty} :
    Values.dynamic (τ :: τs) = false ↔ τ.dynamic = false ∧ Values.dynamic τs = false := by
  simp [Values.dynamic]

theorem validAll_of : (τs : List Ty) → Values.dynamic τs = false → Values.small τs = true →
    (∀ τ ∈ τs, Valid τ) → ValidAll τs
  | [], _, _, _ => validAll_nil
  | τ :: τs, static, small, each => by
    rw [static_cons] at static
    rw [Values.small_cons] at small
    exact validAll_cons static.1 small.1 (each τ (by simp))
      (validAll_of τs static.2 small.2 fun σ m => each σ (by simp [m]))

/-! ## Fixed arrays, words and wide integers -/

theorem chunks_valid {a : Ty} (static : a.dynamic = false) (small : a.small = true)
    (each : Valid a) : (n : Nat) → (ws : List U256) → ws.length = n * a.size →
    ((leavesOk (List.replicate n (leaves a)).flatten ws &&
        chunksOk (canonOk a) a.size n ws) = true ↔
      ∃ xs : List a.denote, xs.length = n ∧ ws = xs.flatMap a.encode)
  | 0, ws, len => by
    have : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    subst this
    exact ⟨fun _ => ⟨[], rfl, rfl⟩, fun _ => rfl⟩
  | n + 1, ws, len => by
    have lenA := length_leaves a small
    have size : a.size ≤ ws.length := by rw [len, Nat.succ_mul]; omega
    rw [List.replicate_succ, List.flatten_cons,
      leavesOk_append _ _ _ (by rw [lenA]; exact size), lenA]
    have rest := chunks_valid static small each n (ws.drop a.size)
      (by simp [len, Nat.succ_mul])
    have split := split_valid
      (enc := fun xs : {xs : List a.denote // xs.length = n} => xs.1.flatMap a.encode)
      static each (rest := fun ws => (leavesOk (List.replicate n (leaves a)).flatten ws &&
        chunksOk (canonOk a) a.size n ws) = true) size
      (by rw [rest]; exact ⟨fun ⟨xs, l, e⟩ => ⟨⟨xs, l⟩, e⟩, fun ⟨⟨xs, l⟩, e⟩ => ⟨xs, l, e⟩⟩)
    show ((leavesOk (leaves a) (ws.take a.size) && leavesOk _ (ws.drop a.size)) &&
      (canonOk a (ws.take a.size) && chunksOk (canonOk a) a.size n (ws.drop a.size))) = true ↔ _
    constructor
    · intro h
      simp only [Bool.and_eq_true] at h
      obtain ⟨x, ⟨xs, l⟩, e⟩ := split.mp ⟨by simp [h.1.1, h.2.1], by simp [h.1.2, h.2.2]⟩
      exact ⟨x :: xs, by simp [l], by rw [e, List.flatMap_cons]⟩
    · rintro ⟨xs, l, e⟩
      match xs, l with
      | x :: xs, l =>
        have ⟨first, after⟩ := split.mpr ⟨x, ⟨xs, by simpa using l⟩, by rw [e, List.flatMap_cons]⟩
        simp only [Bool.and_eq_true] at first after ⊢
        exact ⟨⟨first.1, after.1⟩, first.2, after.2⟩

theorem vector_valid {a : Ty} {n : Nat} {p : 0 < n} (static : a.dynamic = false)
    (small : a.small = true) (each : Valid a) : Valid (.vector a n p) := by
  intro ws len
  have := chunks_valid static small each n ws len
  show (leavesOk (List.replicate n (leaves a)).flatten ws &&
      chunksOk (canonOk a) a.size n ws) = true ↔
    ∃ v : {xs : List a.denote // xs.length = n}, ws = v.1.flatMap a.encode
  rw [this]
  exact ⟨fun ⟨xs, l, e⟩ => ⟨⟨xs, l⟩, e⟩, fun ⟨⟨xs, l⟩, e⟩ => ⟨xs, l, e⟩⟩

theorem word_valid {τ : Ty} (word : isWord τ = true) : Valid τ := by
  intro ws len
  have one : leaves τ = [τ] ∧ canonOk τ ws = true ∧ τ.size = 1 := by
    cases τ <;> first | exact ⟨rfl, rfl, rfl⟩ | cases word
  obtain ⟨one, canon, size⟩ := one
  rw [size] at len
  match ws, len with
  | [w], _ =>
    rw [one, canon, Bool.and_true]
    show (leafOk τ w && true) = true ↔ _
    rw [Bool.and_true]
    exact leaf_valid τ w word

theorem wide_valid (k : Nat) : Valid (.wide k) := by
  intro ws len
  show (leavesOk (List.replicate (k + 2) .u256) ws && true) = true ↔ _
  rw [leavesOk_u256, Bool.and_true]
  exact ⟨fun _ => wide_limbs k ws len, fun _ => rfl⟩

/-! ## Sums -/

theorem altsOk_succ (t : Nat) : (j : Nat) → (τs : List Ty) → (ws : List U256) →
    altsOk (t + 1) (j + 1) τs ws = altsOk t j τs ws
  | _, [], _ => rfl
  | j, τ :: τs, ws => by
    simp only [altsOk, altsOk_succ t (j + 1) τs]
    simp

theorem altsOk_zero : (j : Nat) → (τs : List Ty) → (ws : List U256) →
    ws.length = Values.size τs → (altsOk 0 (j + 1) τs ws = zeros ws)
  | _, [], ws, len => by
    rw [List.eq_nil_of_length_eq_zero len]; rfl
  | j, τ :: τs, ws, len => by
    simp only [Values.size] at len
    simp only [altsOk, altsOk_zero (j + 1) τs (ws.drop τ.size) (by simp; omega)]
    have : (0 == j + 1) = false := by simp
    rw [this, Bool.or_false]
    simp only [zeros]
    rw [← List.all_append, List.take_append_drop]

theorem index_le_pred : (τs : List Ty) → (v : Choice τs) → Choice.index τs v ≤ τs.length - 1
  | [], _ | [_], _ => Nat.zero_le _
  | _ :: _ :: _, .inl _ => Nat.zero_le _
  | _ :: σ :: τs, .inr x => by
    have := index_le_pred (σ :: τs) x
    simp only [Choice.index, List.length_cons] at this ⊢
    omega

theorem zeros_valid {τ : Ty} (head : Valid τ) (ws : List U256) (len : ws.length = τ.size)
    (z : zeros ws = true) : (leavesOk (leaves τ) ws && canonOk τ ws) = true := by
  refine (head ws len).mpr ⟨τ.zero, ?_⟩
  rw [Ty.encode_zero, ← len]
  exact (zeros_iff ws).mp z

theorem zerosAll_valid {τs : List Ty} (all : ValidAll τs) (ws : List U256)
    (len : ws.length = Values.size τs) (z : zeros ws = true) :
    (leavesOk (leavesAll τs) ws && canonAll τs ws) = true := by
  refine (all ws len).mpr ⟨Values.zero τs, ?_⟩
  rw [Values.words_zero, ← len]
  exact (zeros_iff ws).mp z

/-- The alternatives of a sum whose tag is `t` pass the checks exactly when
they are the words of a value of the `t`th, the others zeros. -/
theorem alts_valid : (τs : List Ty) → Values.dynamic τs = false → Values.small τs = true →
    (∀ τ ∈ τs, Valid τ) → (t : Nat) → t ≤ τs.length - 1 → (ws : List U256) →
    ws.length = Values.size τs →
    ((leavesOk (leavesAll τs) ws && altsOk t 0 τs ws && canonAll τs ws) = true ↔
      ∃ v : Choice τs, Choice.index τs v = t ∧ ws = Values.words τs (Choice.spread τs v))
  | [], _, _, _, t, le, ws, len => by
    have : ws = [] := List.eq_nil_of_length_eq_zero len
    subst this
    have : t = 0 := by simpa using le
    subst this
    exact ⟨fun _ => ⟨(), rfl, rfl⟩, fun _ => rfl⟩
  | [τ], _, _, each, t, le, ws, len => by
    have : t = 0 := by simpa using le
    subst this
    have hl : ws.take τ.size = ws :=
      List.take_of_length_le (by simp [Values.size] at len; omega)
    show (leavesOk (leaves τ ++ []) ws && ((zeros (ws.take τ.size) || 0 == 0) && true) &&
        (canonOk τ (ws.take τ.size) && true)) = true ↔
      ∃ x : τ.denote, 0 = 0 ∧ ws = τ.encode x ++ []
    simp only [List.append_nil, hl, beq_self_eq_true, Bool.or_true, Bool.and_true, true_and]
    exact each τ (by simp) ws (by simpa [Values.size] using len)
  | τ :: σ :: τs, static, small, each, 0, _, ws, len => by
    rw [static_cons] at static
    rw [Values.small_cons] at small
    have headV := each τ (by simp)
    have restV : ValidAll (σ :: τs) :=
      validAll_of (σ :: τs) static.2 small.2 (fun τ' m => each τ' (by simp [m]))
    have lenτ := length_leaves τ small.1
    have size : τ.size ≤ ws.length := by simp only [Values.size] at len; omega
    have lenD : (ws.drop τ.size).length = Values.size (σ :: τs) := by
      simp only [Values.size] at len ⊢; simp; omega
    show (leavesOk (leaves τ ++ leavesAll (σ :: τs)) ws &&
        ((zeros (ws.take τ.size) || 0 == 0) && altsOk 0 1 (σ :: τs) (ws.drop τ.size)) &&
        (canonOk τ (ws.take τ.size) && canonAll (σ :: τs) (ws.drop τ.size))) = true ↔
      ∃ v : τ.denote ⊕ Choice (σ :: τs), Choice.index (τ :: σ :: τs) v = 0 ∧
        ws = Values.words (τ :: σ :: τs) (Choice.spread (τ :: σ :: τs) v)
    rw [leavesOk_append _ _ _ (by rw [lenτ]; exact size), lenτ, altsOk_zero 0 _ _ lenD]
    have split := split_valid (enc := fun _ : Unit => List.replicate (Values.size (σ :: τs)) 0)
      static.1 headV (rest := fun d => zeros d = true) size
      (by rw [zeros_iff, lenD]; exact ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩)
    constructor
    · intro h
      simp only [Bool.and_eq_true, beq_self_eq_true, Bool.or_true, Bool.true_and] at h
      obtain ⟨x, _, e⟩ := split.mp ⟨by simp [h.1.1.1, h.2.1], h.1.2⟩
      refine ⟨.inl x, rfl, ?_⟩
      show ws = τ.encode x ++ Values.words (σ :: τs) (Values.zero (σ :: τs))
      rw [Values.words_zero]; exact e
    · rintro ⟨v, idx, e⟩
      cases v with
      | inl x =>
        have e' : ws = τ.encode x ++ List.replicate (Values.size (σ :: τs)) 0 := by
          rw [e]
          show τ.encode x ++ Values.words (σ :: τs) (Values.zero (σ :: τs)) = _
          rw [Values.words_zero]
        have ⟨first, after⟩ := split.mpr ⟨x, (), e'⟩
        have rest := zerosAll_valid restV _ lenD after
        simp only [Bool.and_eq_true, beq_self_eq_true, Bool.or_true, Bool.true_and] at first rest ⊢
        exact ⟨⟨⟨first.1, rest.1⟩, after⟩, first.2, rest.2⟩
      | inr y => exact absurd idx (Nat.succ_ne_zero _)
  | τ :: σ :: τs, static, small, each, t + 1, le, ws, len => by
    rw [static_cons] at static
    rw [Values.small_cons] at small
    have headV := each τ (by simp)
    have lenτ := length_leaves τ small.1
    have size : τ.size ≤ ws.length := by simp only [Values.size] at len; omega
    have lenD : (ws.drop τ.size).length = Values.size (σ :: τs) := by
      simp only [Values.size] at len ⊢; simp; omega
    have tsize : (ws.take τ.size).length = τ.size := by simp; omega
    have ih := alts_valid (σ :: τs) static.2 small.2 (fun τ' m => each τ' (by simp [m])) t
      (by simp at le ⊢; omega) (ws.drop τ.size) lenD
    show (leavesOk (leaves τ ++ leavesAll (σ :: τs)) ws &&
        ((zeros (ws.take τ.size) || t + 1 == 0) && altsOk (t + 1) (0 + 1) (σ :: τs)
          (ws.drop τ.size)) &&
        (canonOk τ (ws.take τ.size) && canonAll (σ :: τs) (ws.drop τ.size))) = true ↔
      ∃ v : τ.denote ⊕ Choice (σ :: τs), Choice.index (τ :: σ :: τs) v = t + 1 ∧
        ws = Values.words (τ :: σ :: τs) (Choice.spread (τ :: σ :: τs) v)
    rw [leavesOk_append _ _ _ (by rw [lenτ]; exact size), lenτ, altsOk_succ]
    have nz : (t + 1 == 0) = false := by simp
    rw [nz, Bool.or_false]
    constructor
    · intro h
      simp only [Bool.and_eq_true] at h
      obtain ⟨y, iy, ey⟩ := ih.mp (by simp [h.1.1.2, h.1.2.2, h.2.2])
      refine ⟨.inr y, by show Choice.index (σ :: τs) y + 1 = t + 1; rw [iy], ?_⟩
      show ws = τ.encode τ.zero ++ Values.words (σ :: τs) (Choice.spread (σ :: τs) y)
      have z := (zeros_iff _).mp h.1.2.1
      rw [tsize] at z
      rw [Ty.encode_zero, ← ey, ← z, List.take_append_drop]
    · rintro ⟨v, idx, e⟩
      cases v with
      | inl x => exact absurd idx.symm (Nat.succ_ne_zero _)
      | inr y =>
        have iy : Choice.index (σ :: τs) y = t := Nat.succ.inj idx
        have e' : ws = List.replicate τ.size 0 ++
            Values.words (σ :: τs) (Choice.spread (σ :: τs) y) := by
          rw [e]
          show τ.encode τ.zero ++ _ = _
          rw [Ty.encode_zero]
        have ⟨t1, d1⟩ := take_append_of e'
        simp only [List.length_replicate] at t1 d1
        have z : zeros (ws.take τ.size) = true := by rw [t1, zeros_iff]; simp
        have first := zeros_valid headV _ tsize z
        have rest := ih.mpr ⟨y, iy, d1⟩
        simp only [Bool.and_eq_true] at first rest ⊢
        exact ⟨⟨⟨first.1, rest.1.1⟩, z, rest.1.2⟩, first.2, rest.2⟩

theorem Limbs.ofNat_one (n : Nat) : Limbs.ofNat 1 n = [BitVec.ofNat 256 n] := by
  simp [Limbs.ofNat]

theorem sum_valid {τs : List Ty} {ns : List String} {l : String}
    (static : Values.dynamic τs = false) (small : (Ty.sum τs ns l).small = true)
    (each : ∀ τ ∈ τs, Valid τ) : Valid (.sum τs ns l) := by
  intro ws len
  simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
  have one := Ty.tagWords_one small.1.1
  match ws, len with
  | [], len => exact absurd len (by simp [Ty.size, one]; omega)
  | tag :: alts, len =>
    have lenA : alts.length = Values.size τs := by
      simp only [Ty.size, one, List.length_cons] at len; omega
    show (leavesOk (.u256 :: leavesAll τs) (tag :: alts) &&
        (decide (tag.toNat ≤ τs.length - 1) && altsOk tag.toNat 0 τs alts && canonAll τs alts)) =
          true ↔
      ∃ v : Choice τs, tag :: alts = Limbs.ofNat (Ty.tagWords τs.length) (Choice.index τs v) ++
        Values.words τs (Choice.spread τs v)
    rw [one, leavesOk_cons, leafOk_u256, Bool.true_and]
    simp only [Limbs.ofNat_one, List.singleton_append, List.cons.injEq]
    constructor
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨v, iv, e⟩ := (alts_valid τs static small.2 each tag.toNat h.2.1.1 alts lenA).mp
        (by simp [h.1, h.2.1.2, h.2.2])
      exact ⟨v, by rw [iv]; exact (BitVec.ofNat_toNat 256 tag).symm.trans (by simp), e⟩
    · rintro ⟨v, iv, e⟩
      have le := index_le_pred τs v
      have tn : tag.toNat = Choice.index τs v := by
        rw [iv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have key := (alts_valid τs static small.2 each tag.toNat (by omega) alts lenA).mpr
        ⟨v, tn.symm, e⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at key ⊢
      exact ⟨key.1.1, ⟨by omega, key.1.2⟩, key.2⟩

/-! ## Every static type -/

mutual
/-- Words of a static, small type's size pass the decoder's checks exactly
when they are the words of a value. -/
theorem valid : (τ : Ty) → τ.dynamic = false → τ.small = true → Valid τ
  | .tuple τs _, static, small => by
    simp only [Ty.small, Bool.and_eq_true] at small
    exact validAll_of τs static small.2 (validEach τs static small.2)
  | .vector a _ _, static, small => by
    simp only [Ty.small, Bool.and_eq_true] at small
    exact vector_valid static small.2 (valid a static small.2)
  | .sum τs _ _, static, small => by
    have s := small
    simp only [Ty.small, Bool.and_eq_true] at s
    exact sum_valid static small (validEach τs static s.2)
  | .wide k, _, _ => wide_valid k
  | .uint _, _, _ | .int _, _, _ | .address, _, _ | .bool, _, _ | .fixed _, _, _ => word_valid rfl
  | .bytes, static, _ | .string, static, _ | .array _, static, _ => by cases static
/-- `valid` of each of some types. -/
theorem validEach : (τs : List Ty) → Values.dynamic τs = false → Values.small τs = true →
    ∀ τ ∈ τs, Valid τ
  | [], _, _ => fun _ mem => nomatch mem
  | τ :: τs, static, small => by
    rw [static_cons] at static
    rw [Values.small_cons] at small
    intro σ mem
    rcases List.mem_cons.mp mem with h | h
    · exact h ▸ valid τ static.1 small.1
    · exact validEach τs static.2 small.2 σ h
end

/-- `valid` of the members of a tuple. -/
theorem validAll (τs : List Ty) (static : Values.dynamic τs = false)
    (small : Values.small τs = true) : ValidAll τs :=
  validAll_of τs static small (validEach τs static small)

end Omegyu.Compile.Codec
