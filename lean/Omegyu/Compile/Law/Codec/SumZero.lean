import Omegyu.Compile.Law.Codec.Members

/-!
# Values at their zeros, leaf by leaf

What `ownCheck` asks of an alternative a sum does not hold, by its leaves:
each word zero, and each byte string or array (`isPtr`) of no bytes or
values, its length word in memory zero (`leafZero`).  `leaves_zero`: that
holds exactly of the type's zero. `Leaves` gives exact counts, including
for arrays of empty tuples. `leaves_above`: the addresses among the leaves
are at least `lo`.

An isolated copy of `leafZero` reading one word after the length
breaks `leaves_zero`. The unchanged copy checks.
-/

namespace Omegyu.Compile.Codec

open Sim

/-- Whether a leaf is an address in memory: of a byte string or an array. -/
def isPtr : Ty → Bool
  | .bytes | .string | .array _ => true
  | _ => false

/-- A relation of each leaf type and its word, in turn, as far as both go. -/
def Leafwise (R : Ty → U256 → Prop) : List Ty → List U256 → Prop
  | σ :: ls, w :: ws => R σ w ∧ Leafwise R ls ws
  | _, _ => True

/-- A leaf at its zero: a word zero, a byte string or an array with a zero
length word in memory. -/
def leafZero (M : Ir.Memory) (σ : Ty) (w : U256) : Prop :=
  if isPtr σ then M.loadWord w.toNat = 0 else w = 0

theorem leafwise_append (R : Ty → U256 → Prop) : (l₁ l₂ : List Ty) → (ws : List U256) →
    Leafwise R (l₁ ++ l₂) ws ↔
      Leafwise R l₁ (ws.take l₁.length) ∧ Leafwise R l₂ (ws.drop l₁.length)
  | [], _, _ => by simp [Leafwise]
  | σ :: l₁, l₂, [] => by cases l₂ <;> simp [Leafwise]
  | σ :: l₁, l₂, w :: ws => by
    simp only [List.cons_append, Leafwise, List.length_cons, List.take_succ_cons,
      List.drop_succ_cons, leafwise_append R l₁ l₂ ws, and_assoc]

theorem leafwise_chunks (R : Ty → U256 → Prop) (L : List Ty) :
    (n : Nat) → (ws : List U256) →
    Leafwise R ((List.replicate n L).flatten) ws ↔
      ∀ i < n, Leafwise R L ((ws.drop (i * L.length)).take L.length)
  | 0, ws => by simp [Leafwise]
  | n + 1, ws => by
    rw [List.replicate_succ, List.flatten_cons, leafwise_append, leafwise_chunks R L n]
    constructor
    · rintro ⟨first, rest⟩ i lt
      cases i with
      | zero => simpa using first
      | succ i =>
        have := rest i (by omega)
        rwa [List.drop_drop, Nat.add_comm, ← Nat.succ_mul] at this
    · intro all
      refine ⟨by simpa using all 0 (by omega), fun i lt => ?_⟩
      have := all (i + 1) (by omega)
      rwa [List.drop_drop, Nat.add_comm L.length, ← Nat.succ_mul]

/-- Leaves that are words only are at their zeros when every word is. -/
theorem leafwise_words (M : Ir.Memory) : (ls : List Ty) → (ws : List U256) →
    (∀ σ ∈ ls, isPtr σ = false) → ls.length = ws.length →
    (Leafwise (leafZero M) ls ws ↔ ws = List.replicate ws.length 0)
  | [], [], _, _ => by simp [Leafwise]
  | σ :: ls, w :: ws, words, len => by
    have rest := leafwise_words M ls ws (fun τ m => words τ (List.mem_cons_of_mem _ m))
      (by simpa using len)
    simp only [Leafwise, leafZero, words σ List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      rest, List.length_cons, List.replicate_succ, List.cons.injEq]
  | [], _ :: _, _, len | _ :: _, [], _, len => by simp at len

theorem isPtr_static {σ : Ty} (static : σ.dynamic = false) : isPtr σ = false := by
  cases σ <;> first | rfl | simp [Ty.dynamic] at static

/-- A static value's leaves are at their zeros exactly when it is its
type's zero. -/
theorem static_zero (M : Ir.Memory) (τ : Ty) (static : τ.dynamic = false) (small : τ.small = true)
    (x : τ.denote) : Leafwise (leafZero M) (leaves τ) (τ.encode x) ↔ x = τ.zero := by
  have len := length_leaves τ small
  rw [leafwise_words M _ _ (fun σ m => isPtr_static (leaves_static τ static σ m))
    (by rw [len, Ty.length_encode τ x static]), Ty.length_encode τ x static, ← Ty.encode_zero,
    Ty.encode_inj τ (Ty.fits_of_static τ x static) (Ty.fits_of_static τ τ.zero static)]

/-- A sum at its zero: the first alternative's zero. -/
theorem Choice.zero_iff : (τs : List Ty) → (v : Choice τs) →
    (Choice.index τs v = 0 ∧ Choice.spread τs v = Values.zero τs ↔ v = Choice.zero τs)
  | [], () => by simp [Choice.index, Choice.spread, Values.zero, Choice.zero]
  | [_], x => by simp [Choice.index, Choice.spread, Values.zero, Choice.zero]
  | _ :: _ :: _, .inl x => by simp [Choice.index, Choice.spread, Values.zero, Choice.zero]
  | _ :: σ :: τs, .inr x => by simp [Choice.index, Choice.spread, Choice.zero]

theorem ofNat_eq_zero {n : Nat} (lt : n < 2 ^ 256) : BitVec.ofNat 256 n = 0 ↔ n = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at this
  · rintro rfl; rfl

mutual
/-- The leaves of a value are at their zeros exactly when it is its type's
zero. -/
theorem leaves_zero {M : Ir.Memory} {lo heap : Nat} :
    (τ : Ty) → τ.small = true → (x : τ.denote) → (ws : List U256) →
      Leaves M lo heap τ x ws → (Leafwise (leafZero M) (leaves τ) ws ↔ x = τ.zero)
  | .tuple τs _, small, xs, ws, leaves => by
    simp only [Ty.small, Bool.and_eq_true] at small
    exact leavesAll_zero τs small.2 xs ws leaves
  | .vector a n p, small, ⟨xs, len⟩, ws, ⟨size, chunks⟩ => by
    simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
    have lenL := length_leaves a small.2
    simp only [leaves]
    rw [leafwise_chunks, lenL]
    show _ ↔ (⟨xs, len⟩ : { xs : List a.denote // xs.length = n }) = ⟨_, _⟩
    rw [Subtype.mk.injEq, List.eq_replicate_iff]
    constructor
    · intro all
      refine ⟨len, fun y m => ?_⟩
      obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m
      exact (leaves_zero a small.2 xs[i] _ (chunks i lt)).mp (all i (len ▸ lt))
    · rintro ⟨_, all⟩ i lt
      have lt' : i < xs.length := by omega
      exact (leaves_zero a small.2 xs[i] _ (chunks i lt')).mpr
        (all _ (List.getElem_mem lt'))
  | .sum τs _ _, small, v, ws, ⟨⟨head, _⟩, rest⟩ => by
    simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
    cases ws with
    | nil => cases head
    | cons w ws =>
      simp only [List.head?_cons, Option.some.injEq] at head
      simp only [leaves, Leafwise, leafZero, isPtr, Bool.false_eq_true, ↓reduceIte]
      rw [head, ofNat_eq_zero (by have := Choice.index_le τs v; omega),
        leavesAll_zero τs small.2 _ ws rest]
      exact Choice.zero_iff τs v
  | .bytes, _, x, _, ⟨p, rfl, _, top, high, length, _⟩
  | .string, _, x, _, ⟨p, rfl, _, top, high, length, _⟩ => by
    have fits : x.length < 2 ^ 256 := by omega
    simp only [leaves, Leafwise, leafZero, isPtr, ↓reduceIte, length, and_true,
      ofNat_eq_zero fits, List.length_eq_zero_iff]
    rfl
  | .array a, _, xs, _, ⟨p, rfl, _, _, _, length, _⟩ => by
    simp only [leaves, Leafwise, leafZero, isPtr, ↓reduceIte, and_true,
      ← BitVec.toNat_inj, length]
    exact List.length_eq_zero_iff
  | .uint _, small, x, _, rfl => static_zero M _ rfl small x
  | .int _, small, x, _, rfl => static_zero M _ rfl small x
  | .wide _, small, x, _, rfl => static_zero M _ rfl small x
  | .address, small, x, _, rfl => static_zero M _ rfl small x
  | .bool, small, x, _, rfl => static_zero M _ rfl small x
  | .fixed _, small, x, _, rfl => static_zero M _ rfl small x
/-- `leaves_zero` of the members of a tuple. -/
theorem leavesAll_zero {M : Ir.Memory} {lo heap : Nat} :
    (τs : List Ty) → Values.small τs = true → (xs : Values τs) → (ws : List U256) →
      LeavesAll M lo heap τs xs ws →
      (Leafwise (leafZero M) (leavesAll τs) ws ↔ xs = Values.zero τs)
  | [], _, (), _, _ => by simp [leavesAll, Leafwise, Values.zero]
  | τ :: τs, small, (x, xs), ws, ⟨first, rest⟩ => by
    rw [Values.small_cons] at small
    simp only [leavesAll, Values.zero]
    rw [leafwise_append, length_leaves τ small.1, leaves_zero τ small.1 x _ first,
      leavesAll_zero τs small.2 xs _ rest, Prod.mk.injEq]
end

/-- A leaf that is an address in memory is at `lo` or above. -/
def ptrAbove (lo : Nat) (σ : Ty) (w : U256) : Prop := isPtr σ = true → lo ≤ w.toNat

theorem leafwise_of {R : Ty → U256 → Prop} : (ls : List Ty) → (ws : List U256) →
    (∀ σ ∈ ls, ∀ w, R σ w) → Leafwise R ls ws
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | σ :: ls, w :: ws, all =>
    ⟨all σ List.mem_cons_self w, leafwise_of ls ws fun τ m => all τ (List.mem_cons_of_mem _ m)⟩

theorem static_above (lo : Nat) (τ : Ty) (static : τ.dynamic = false) (ws : List U256) :
    Leafwise (ptrAbove lo) (leaves τ) ws :=
  leafwise_of _ _ fun σ m _ ptr => by
    rw [isPtr_static (leaves_static τ static σ m)] at ptr
    cases ptr

mutual
/-- The addresses among the leaves of a value are at `lo` or above. -/
theorem leaves_above {M : Ir.Memory} {lo heap : Nat} :
    (τ : Ty) → τ.small = true → (x : τ.denote) → (ws : List U256) →
      Leaves M lo heap τ x ws → Leafwise (ptrAbove lo) (leaves τ) ws
  | .tuple τs _, small, xs, ws, leaves => by
    simp only [Ty.small, Bool.and_eq_true] at small
    exact leavesAll_above τs small.2 xs ws leaves
  | .vector a n p, small, ⟨xs, len⟩, ws, ⟨_, chunks⟩ => by
    simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
    simp only [leaves]
    rw [leafwise_chunks, length_leaves a small.2]
    intro i lt
    exact leaves_above a small.2 xs[i] _ (chunks i (by show i < xs.length; omega))
  | .sum τs _ _, small, v, ws, ⟨⟨head, _⟩, rest⟩ => by
    simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
    cases ws with
    | nil => cases head
    | cons w ws =>
      show ptrAbove lo .u256 w ∧ Leafwise (ptrAbove lo) (leavesAll τs) ws
      exact ⟨fun ptr => by simp [isPtr] at ptr, leavesAll_above τs small.2 _ ws rest⟩
  | .bytes, _, _, _, leaves | .string, _, _, _, leaves => by
    obtain ⟨_, rfl, text⟩ := leaves
    exact ⟨fun _ => text.1, trivial⟩
  | .array _, _, _, _, leaves => by
    obtain ⟨_, rfl, low, _⟩ := leaves
    exact ⟨fun _ => low, trivial⟩
  | .uint _, _, _, ws, _ => static_above lo _ rfl ws
  | .int _, _, _, ws, _ => static_above lo _ rfl ws
  | .wide _, _, _, ws, _ => static_above lo _ rfl ws
  | .address, _, _, ws, _ => static_above lo _ rfl ws
  | .bool, _, _, ws, _ => static_above lo _ rfl ws
  | .fixed _, _, _, ws, _ => static_above lo _ rfl ws
/-- `leaves_above` of the members of a tuple. -/
theorem leavesAll_above {M : Ir.Memory} {lo heap : Nat} :
    (τs : List Ty) → Values.small τs = true → (xs : Values τs) → (ws : List U256) →
      LeavesAll M lo heap τs xs ws → Leafwise (ptrAbove lo) (leavesAll τs) ws
  | [], _, _, _, _ => by simp [leavesAll, Leafwise]
  | τ :: τs, small, (x, xs), ws, ⟨first, rest⟩ => by
    rw [Values.small_cons] at small
    simp only [leavesAll]
    rw [leafwise_append, length_leaves τ small.1]
    exact ⟨leaves_above τ small.1 x _ first, leavesAll_above τs small.2 xs _ rest⟩
end

end Omegyu.Compile.Codec
