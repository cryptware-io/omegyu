import Omegyu.Lang.Layout
import Omegyu.Logic.Encoding

/-!
# Distinct words of storage are kept at distinct slots

The compiled contract keeps a structure at the slots from where it is
placed: a value in its slots, the two structures of a product one after the
other, a mapping's entry at the hash of the key's words (`Ty.encode`) and
the mapping's slot, a list's count at its slot and its elements in a row
from the hash of that slot, as Solidity keeps an array's, and a sum's tag at
its slot and its alternatives one after the other after it.  A value takes
a slot for each of its leaves (`Ty.trace`): a byte string or an array its
length or count there, and its words or values from the hash of that slot
on, laid out again as values are.  `Layout.slot_injective` is why that is
sound: under a layout, two words of storage at the same slot are the same
word; `Layout.key_injective` adds that entries of distinct keys are apart.

The way to a word's slot is a list of hops (`Slot.Hop`): hash some words
followed by the slot reached so far, moved by an offset.  `Shape.trace` is
the hops to a word and the offset after the last.  Up to the first hash the
layout's evidence keeps roots apart; past one the proof rests on the hash,
of which `Hash.Separates` says what is assumed: of the inputs hashed on the
way, each with the offset used after it, no two results plus their offsets
meet, and none falls among the slots the layout reserves.  No function to
256 bits has this property on every input, and a list's elements run as far
as its count, so the assumption is stated on a set of inputs and offsets,
`used`. Collision resistance alone cannot exclude a deliberately chosen
slot or index that meets a shifted hash. `StorageWindow` checks reserved
intervals and `StorageScope` checks the offsets of a finite execution.

Mutations the proofs reject, each tried as a well-typed change to
`Omegyu/Lang/Layout.lean`, or to `Shape.trace`, `Ty.trace` and `Ty.Within`
here:

* Adding the number of roots to each namespace base breaks `For.namespace_base`.
* Adding one after clearing the low byte breaks `namespace_aligned`.
* Allowing a root to end at `2 ^ 256 + 1` in `Layout.Fits` breaks
  `Layout.Reserves.lt`.
* Allowing a hash with zero offset to hit a reserved slot in
  `Hash.Separates.clear` breaks both mixed cases of `Slot.chain_inj`.

* `place` not advancing the transient region past a root it placed:
  `place_lower` and `place_apart` fail.
* `after` moving the second layout one slot short of the first's extent:
  its proof that the two are apart fails.
* `Shape.span` of a sum without its tag's slot (`spans alts`): `first_lt`
  fails, on which `trace_inj` and `slot_injective` rest.
* `Shape.span` of a product as its larger component's: `first_lt` fails.
* `Shape.traceAlts` putting every alternative right after the tag, as a
  union would: `traceAlts_get` fails, on which `first_lt` and `trace_inj`
  rest.
* `Ty.trace` of an array's value without the move past the values before
  it (`i.toNat` for `i.toNat * a.size`): `Ty.trace_inj_within` fails.
* `Ty.trace` of a byte string's words in its own slots, without the hash
  (`([], i.toNat + o)`): `Ty.Within.hops` and `Ty.first_lt_within` fail.
* `Ty.Within.entry` with its bound on the index weakened to
  `i.toNat ≤ n`: `Ty.first_lt_within` fails.
* `Shape.trace` of a key hashing its first word alone (`⟨ws.take 1, 0⟩`):
  `trace_inj` fails, and with it `slot_injective` and `key_injective`.
-/

namespace Omegyu

namespace Slot

/-- A hash on the way to a word's slot: of these words followed by the slot
reached so far moved by the offset.  A mapping's key hashes its words; a
list, an array or a byte string its own slot alone, `[]`. -/
structure Hop where
  words : List U256
  offset : Nat
  deriving DecidableEq, Repr

/-- The hops to a word and the offset after the last. -/
abbrev Trace := List Hop × Nat

/-- The trace from a slot a number of slots further on. -/
def shift (n : Nat) : Trace → Trace
  | ([], f) => ([], n + f)
  | (h :: hs, f) => (⟨h.words, n + h.offset⟩ :: hs, f)

/-- The offset before the first hash, or of the word when there is none. -/
def first : Trace → Nat
  | ([], f) => f
  | (h :: _, _) => h.offset

theorem first_nil (f : Nat) : first ([], f) = f := rfl

theorem first_shift (n : Nat) : (t : Trace) → first (shift n t) = n + first t
  | ([], _) => rfl
  | (_ :: _, _) => rfl

theorem shift_zero : (t : Trace) → shift 0 t = t
  | ([], _) => by simp [shift]
  | (_ :: _, _) => by simp [shift]

theorem shift_shift (m n : Nat) : (t : Trace) → shift m (shift n t) = shift (m + n) t
  | ([], _) => by simp [shift, Nat.add_assoc]
  | (_ :: _, _) => by simp [shift, Nat.add_assoc]

theorem shift_inj {n : Nat} : {t t' : Trace} → shift n t = shift n t' → t = t'
  | ([], f), ([], f'), same => by simp [shift] at same; simp [same]
  | ([], _), (_ :: _, _), same => by simp [shift] at same
  | (_ :: _, _), ([], _), same => by simp [shift] at same
  | (h :: hs, f), (h' :: hs', f'), same => by
    simp only [shift, Prod.mk.injEq, List.cons.injEq, Hop.mk.injEq] at same
    obtain ⟨⟨⟨words, offset⟩, rest⟩, last⟩ := same
    have : h = h' := by cases h; cases h'; simp_all
    simp [this, rest, last]

theorem length_shift (n : Nat) : (t : Trace) → (shift n t).1.length = t.1.length
  | ([], _) => rfl
  | (_ :: _, _) => rfl

/-- Words `size` apart from a first, each moved by less than `size`: the
same index and move when they meet. -/
theorem index_eq {size i i' o o' : Nat} (small : o < size) (small' : o' < size)
    (same : i * size + o = i' * size + o') : i = i' ∧ o = o' := by
  have pos : 0 < size := by omega
  have div : ∀ {k r : Nat}, r < size → (k * size + r) / size = k := fun {k r} lt => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt lt, Nat.zero_add]
  have first : (i * size + o) / size = i := div small
  have second : (i' * size + o') / size = i' := div small'
  have index : i = i' := by rw [← first, ← second, same]
  subst index
  exact ⟨rfl, by omega⟩

/-- The slot hops lead to from a slot, the hops taken last first. -/
def chain (hash : List U256 → U256) (base : U256) : List Hop → U256
  | [] => base
  | h :: rest => hash (h.words ++ [chain hash base rest + BitVec.ofNat 256 h.offset])

/-- The slot of a word: from a root's base through the hops, then the
offset after the last. -/
def of (hash : List U256 → U256) (base : Nat) (t : Trace) : U256 :=
  chain hash (BitVec.ofNat 256 base) t.1.reverse + BitVec.ofNat 256 t.2

/-- The offset of the first hop of hops taken last first, or the one
given when there is none. -/
def bottom : List Hop → Nat → Nat
  | [], f => f
  | h :: rest, _ => bottom rest h.offset

theorem bottom_last (h : Hop) : (rs : List Hop) → (f : Nat) → bottom (rs ++ [h]) f = h.offset
  | [], _ => rfl
  | _ :: rs, _ => bottom_last h rs _

theorem bottom_reverse : (t : Trace) → bottom t.1.reverse t.2 = first t
  | ([], _) => rfl
  | (h :: hs, f) => by
    simp only [List.reverse_cons, first]
    exact bottom_last h hs.reverse f

/-- The hash inputs and offsets touched in each independent EVM storage region. -/
abbrev Footprint := Region → List U256 → Nat → Prop

/-- Every input hashed on the way, with the offset used after it, is one of
`used`.  The hops are taken last first. -/
def Used (hash : List U256 → U256) (used : List U256 → Nat → Prop) (base : U256) :
    List Hop → Nat → Prop
  | [], _ => True
  | h :: rest, after =>
    used (h.words ++ [chain hash base rest + BitVec.ofNat 256 h.offset]) after
      ∧ Used hash used base rest h.offset

end Slot

/-- A slot in one of the ranges actually occupied by the layout. -/
def Layout.Reserves (l : Layout) (r : Region) (n : Nat) : Prop :=
  ∃ p ∈ l.placed, p.decl.region = r ∧ p.base ≤ n ∧ n < p.stop

instance (l : Layout) (r : Region) (n : Nat) : Decidable (l.Reserves r n) := by
  unfold Layout.Reserves
  infer_instance

theorem Layout.Reserves.lt {l : Layout} {r : Region} {n : Nat} (h : l.Reserves r n) :
    n < 2 ^ 256 := by
  obtain ⟨p, mem, _, _, lt⟩ := h
  exact Nat.lt_of_lt_of_le lt (l.fits p mem).2

/-- Within each region, shifted hash outputs must identify their input and offset
and lie outside that region's static reservations. -/
structure Hash.Separates (hash : List U256 → U256) (used : Slot.Footprint)
    (l : Layout) : Prop where
  entries : ∀ {r : Region} {ws ws' : List U256} {i j : Nat}, used r ws i → used r ws' j →
    hash ws + BitVec.ofNat 256 i = hash ws' + BitVec.ofNat 256 j → ws = ws' ∧ i = j
  clear : ∀ {r : Region} {ws : List U256} {i : Nat}, used r ws i →
    ¬l.Reserves r (hash ws + BitVec.ofNat 256 i).toNat

namespace Hash

/-- Words below `2 ^ 64` as one number, a digit of `2 ^ 65` each. -/
def code : List U256 → Nat
  | [] => 0
  | w :: ws => 1 + w.toNat + 2 ^ 65 * code ws

theorem code_inj : {ws ws' : List U256} → (∀ w ∈ ws, w.toNat < 2 ^ 64) →
    (∀ w ∈ ws', w.toNat < 2 ^ 64) → code ws = code ws' → ws = ws'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, same => by simp only [code] at same; omega
  | _ :: _, [], _, _, same => by simp only [code] at same; omega
  | w :: ws, w' :: ws', small, small', same => by
    have hw := small w (by simp)
    have hw' := small' w' (by simp)
    simp only [code] at same
    have words : w.toNat = w'.toNat := by omega
    have rest : code ws = code ws' := by omega
    rw [BitVec.eq_of_toNat_eq words,
      code_inj (fun x m => small x (by simp [m])) (fun x m => small' x (by simp [m])) rest]

theorem code_lt : {ws : List U256} → ws.length ≤ 2 → (∀ w ∈ ws, w.toNat < 2 ^ 64) →
    code ws < 2 ^ 131
  | [], _, _ => by simp [code]
  | [a], _, small => by have := small a (by simp); simp only [code]; omega
  | [a, b], _, small => by
    have := small a (by simp)
    have := small b (by simp)
    simp only [code]
    omega
  | _ :: _ :: _ :: _, short, _ => by simp at short

/-- The assumption can be met: this function separates on up to two words
below `2 ^ 64` and offsets below `2 ^ 16`.  It shows that `Hash.Separates`
does not contradict itself, and nothing about Keccak-256. -/
theorem Separates.met (l : Layout) (low : ∀ p ∈ l.placed, p.stop ≤ 2 ^ 64) :
    Hash.Separates (fun ws => BitVec.ofNat 256 (2 ^ 200 + 2 ^ 16 * code ws))
      (fun _ ws i => ws.length ≤ 2 ∧ (∀ w ∈ ws, w.toNat < 2 ^ 64) ∧ i < 2 ^ 16) l where
  entries := by
    intro r ws ws' i j ⟨short, small, hi⟩ ⟨short', small', hj⟩ same
    have bound := code_lt short small
    have bound' := code_lt short' small'
    have nat := congrArg BitVec.toNat same
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at nat
    have codes : code ws = code ws' := by omega
    exact ⟨code_inj small small' codes, by omega⟩
  clear := by
    intro r ws i ⟨short, small, hi⟩ ⟨p, mem, _, _, inside⟩
    have stop := low p mem
    have bound := code_lt short small
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at inside
    omega

end Hash

namespace Slot

variable {hash : List U256 → U256} {used : Slot.Footprint}

/-- Hops from reserved slots that end at the same slot started at
the same slot plus their first offsets, and from the same slot they are the
same hops. -/
theorem chain_inj {l : Layout} {r : Region} (sep : Hash.Separates hash used l)
    {b b' : U256} :
    ∀ {rs rs' : List Hop} {f f' : Nat}, Used hash (used r) b rs f → Used hash (used r) b' rs' f' →
      l.Reserves r (b.toNat + bottom rs f) → l.Reserves r (b'.toNat + bottom rs' f') →
      chain hash b rs + BitVec.ofNat 256 f = chain hash b' rs' + BitVec.ofNat 256 f' →
      b.toNat + bottom rs f = b'.toNat + bottom rs' f' ∧ (b = b' → rs = rs' ∧ f = f')
  | [], [], f, f', _, _, small, small', same => by
    have bound := small.lt
    have bound' := small'.lt
    simp only [bottom, chain] at bound bound' same ⊢
    have nat := congrArg BitVec.toNat same
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at nat
    refine ⟨by omega, fun bases => ?_⟩
    subst bases
    simp only [true_and]
    omega
  | [], h' :: rest', f, f', _, hashed', small, _, same => by
    have clear := sep.clear hashed'.1
    simp only [bottom, chain] at small same
    rw [← same] at clear
    refine False.elim (clear ?_)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show f < 2 ^ 256 by have := small.lt; omega),
      Nat.mod_eq_of_lt small.lt]
    exact small
  | h :: rest, [], f, f', hashed, _, _, small', same => by
    have clear := sep.clear hashed.1
    simp only [bottom, chain] at small' same
    rw [same] at clear
    refine False.elim (clear ?_)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show f' < 2 ^ 256 by have := small'.lt; omega),
      Nat.mod_eq_of_lt small'.lt]
    exact small'
  | h :: rest, h' :: rest', f, f', hashed, hashed', small, small', same => by
    simp only [chain] at same
    obtain ⟨inputs, rfl⟩ := sep.entries hashed.1 hashed'.1 same
    obtain ⟨words, inner⟩ := List.append_singleton_inj.mp inputs
    obtain ⟨bases, below⟩ := chain_inj sep hashed.2 hashed'.2 small small' inner
    refine ⟨bases, fun same => ?_⟩
    obtain ⟨rfl, offsets⟩ := below same
    have : h = h' := by cases h; cases h'; simp_all
    exact ⟨by rw [this], rfl⟩

end Slot

/-! ## The words of a value -/

mutual
/-- The hops to a word of a value kept from a slot, and the offset after
the last.  The empty way is to the value's own slots, a slot a leaf.  `.fst`
and `.snd` go into the first member of a tuple and into its others,
`.item i` into the value `i` of a fixed array, or of an array, whose values
are kept from the hash of its slot as a byte string's words are, and
`.alt i` into an alternative of a sum, after its tag. -/
def Ty.trace : Ty → List Step → Nat → Slot.Trace
  | .tuple τs _, path, o => Values.trace τs path o
  | .vector a _ _, .item i :: path, o => Slot.shift (i.toNat * a.size) (a.trace path o)
  | .array a, .item i :: path, o =>
    let t := Slot.shift (i.toNat * a.size) (a.trace path o)
    (⟨[], 0⟩ :: t.1, t.2)
  | .bytes, [.item i], o | .string, [.item i], o => ([⟨[], 0⟩], i.toNat + o)
  | .sum τs _ _, .alt i :: path, o =>
    Slot.shift (Ty.tagWords τs.length) (Values.traceAlt τs i path o)
  | _, _, o => ([], o)
/-- `Ty.trace` into the members of a tuple. -/
def Values.trace : List Ty → List Step → Nat → Slot.Trace
  | τ :: _, .fst :: path, o => τ.trace path o
  | τ :: τs, .snd :: path, o => Slot.shift τ.size (Values.trace τs path o)
  | _, _, o => ([], o)
/-- `Ty.trace` into the alternative at an index of some laid out one after
the other. -/
def Values.traceAlt : List Ty → Nat → List Step → Nat → Slot.Trace
  | τ :: _, 0, path, o => τ.trace path o
  | τ :: τs, i + 1, path, o => Slot.shift τ.size (Values.traceAlt τs i path o)
  | [], _, _, o => ([], o)
end

/-- A way into a value past a hash: to a value of an array or a word of a
byte string, kept from the hash of its slot, through members, values of
fixed arrays, alternatives and values of arrays on the way.  The words of
the value's own slots are reached by the empty way, which is not one. -/
inductive Ty.Within : Ty → List Step → Ty → Prop
  | element {a : Ty} {i : U256} : Ty.Within (.array a) [.item i] a
  | deeper {a σ : Ty} {i : U256} {path : List Step} :
    Ty.Within a path σ → Ty.Within (.array a) (.item i :: path) σ
  | byte {i : U256} : Ty.Within .bytes [.item i] .u256
  | char {i : U256} : Ty.Within .string [.item i] .u256
  | fst {τ σ : Ty} {τs : List Ty} {names : List String} {path : List Step} :
    Ty.Within τ path σ → Ty.Within (.tuple (τ :: τs) names) (.fst :: path) σ
  | snd {τ σ : Ty} {τs : List Ty} {names : List String} {path : List Step} :
    Ty.Within (.tuple τs names) path σ → Ty.Within (.tuple (τ :: τs) names) (.snd :: path) σ
  | entry {a σ : Ty} {n : Nat} {pos : 0 < n} {i : U256} {path : List Step} :
    i.toNat < n → Ty.Within a path σ → Ty.Within (.vector a n pos) (.item i :: path) σ
  | alt {τs : List Ty} {names : List String} {label : String} {i : Nat} {τ σ : Ty}
    {path : List Step} :
    τs[i]? = some τ → Ty.Within τ path σ → Ty.Within (.sum τs names label) (.alt i :: path) σ

namespace Ty

theorem trace_nil (o : Nat) : (τ : Ty) → τ.trace [] o = ([], o)
  | .tuple [] _ | .tuple (_ :: _) _ => rfl
  | .uint _ | .int _ | .address | .bool | .fixed _ | .bytes | .string | .array _ | .vector .. => rfl
  | .wide _ | .sum .. => rfl

/-- An alternative's trace is its own moved past the alternatives before
it. -/
theorem traceAlt_get {path : List Step} {o : Nat} :
    (τs : List Ty) → (i : Nat) → {τ : Ty} → τs[i]? = some τ →
      Values.traceAlt τs i path o = Slot.shift (Values.size (τs.take i)) (τ.trace path o)
  | [], _, _, get => by simp at get
  | σ :: _, 0, _, get => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at get
    subst get
    simp [Values.traceAlt, Values.size, Slot.shift_zero]
  | σ :: τs, i + 1, τ, get => by
    simp only [List.getElem?_cons_succ] at get
    simp only [Values.traceAlt, traceAlt_get τs i get, Slot.shift_shift, List.take_succ_cons,
      Values.size]

/-- The alternatives before one and the one itself take no more words than
all of them. -/
theorem size_take_add_le : (τs : List Ty) → (i : Nat) → {τ : Ty} → τs[i]? = some τ →
    Values.size (τs.take i) + τ.size ≤ Values.size τs
  | [], _, _, get => by simp at get
  | σ :: _, 0, _, get => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at get
    subst get
    simp [Values.size]
  | σ :: τs, i + 1, τ, get => by
    simp only [List.getElem?_cons_succ] at get
    have := size_take_add_le τs i get
    simp only [List.take_succ_cons, Values.size]
    omega

/-- An alternative ends where a later one begins, or before. -/
theorem size_take_add_le_take : (τs : List Ty) → (i j : Nat) → i < j → {τ : Ty} →
    τs[i]? = some τ → Values.size (τs.take i) + τ.size ≤ Values.size (τs.take j)
  | [], _, _, _, _, get => by simp at get
  | σ :: _, 0, j + 1, _, _, get => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at get
    subst get
    simp [Values.size]
  | σ :: τs, i + 1, j + 1, lt, τ, get => by
    simp only [List.getElem?_cons_succ] at get
    have := size_take_add_le_take τs i j (by omega) get
    simp only [List.take_succ_cons, Values.size]
    omega

theorem shift_ne_nil {n : Nat} {t : Slot.Trace} (hops : t.1 ≠ []) : (Slot.shift n t).1 ≠ [] :=
  fun empty => hops (List.eq_nil_of_length_eq_zero
    (by rw [← Slot.length_shift n t, empty, List.length_nil]))

/-- A way past a hash has a hop. -/
theorem Within.hops {τ σ : Ty} {path : List Step} (within : τ.Within path σ) (o : Nat) :
    (τ.trace path o).1 ≠ [] := by
  induction within with
  | element | deeper | byte | char => simp [Ty.trace]
  | fst _ ih => simpa [Ty.trace, Values.trace] using ih
  | snd _ ih =>
    simp only [Ty.trace, Values.trace] at ih ⊢
    exact shift_ne_nil ih
  | entry _ _ ih =>
    simp only [Ty.trace]
    exact shift_ne_nil ih
  | @alt τs _ _ i _ _ _ get _ ih =>
    simp only [Ty.trace, traceAlt_get τs i get]
    exact shift_ne_nil (shift_ne_nil ih)

/-- A word past a hash on a way into a value is past a hash of one of the
value's own slots. -/
theorem first_lt_within {τ σ : Ty} {path : List Step} (within : τ.Within path σ) {o : Nat}
    (small : o < σ.size) : Slot.first (τ.trace path o) < τ.size := by
  induction within with
  | element | deeper | byte | char => simp [Ty.trace, Slot.first, Ty.size]
  | @fst τ _ τs _ _ _ ih =>
    have := ih small
    simp only [Ty.trace, Values.trace, Ty.size, Values.size] at this ⊢
    omega
  | @snd τ _ τs _ _ _ ih =>
    have := ih small
    simp only [Ty.trace, Values.trace, Ty.size, Values.size, Slot.first_shift] at this ⊢
    omega
  | @entry a _ n _ i _ lt _ ih =>
    have := ih small
    have bound : (i.toNat + 1) * a.size ≤ n * a.size := Nat.mul_le_mul_right _ lt
    simp only [Ty.trace, Ty.size, Slot.first_shift, Nat.succ_mul] at this bound ⊢
    omega
  | @alt τs _ _ i _ _ _ get _ ih =>
    have := ih small
    have := size_take_add_le τs i get
    simp only [Ty.trace, Ty.size, traceAlt_get τs i get, Slot.first_shift]
    omega

/-- Two words past hashes on ways into a value, with the same hops and
offset, are the same word. -/
theorem trace_inj_within {τ σ : Ty} {path : List Step} (within : τ.Within path σ) :
    ∀ {path' : List Step} {σ' : Ty} {o o' : Nat}, τ.Within path' σ' → o < σ.size →
      o' < σ'.size → τ.trace path o = τ.trace path' o' → path = path' ∧ o = o' := by
  induction within with
  | @element a i =>
    intro path' σ' o o' within' small small' same
    cases within' with
    | @element _ i' =>
      simp only [Ty.trace, trace_nil, Slot.shift, Prod.mk.injEq, true_and] at same
      obtain ⟨index, rfl⟩ := Slot.index_eq small small' same
      exact ⟨by rw [BitVec.eq_of_toNat_eq index], rfl⟩
    | @deeper _ _ i' inner within'' =>
      have hops := within''.hops o'
      have lengths := congrArg (·.1.length) same
      simp only [Ty.trace, trace_nil, List.length_cons, Slot.length_shift,
        List.length_nil] at lengths
      exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hops
  | @deeper a σ i path inner ih =>
    intro path' σ' o o' within' small small' same
    cases within' with
    | @element _ i' =>
      have hops := inner.hops o
      have lengths := congrArg (·.1.length) same
      simp only [Ty.trace, trace_nil, List.length_cons, Slot.length_shift,
        List.length_nil] at lengths
      exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hops
    | @deeper _ _ i' path' within'' =>
      simp only [Ty.trace, Prod.mk.injEq, List.cons.injEq, true_and] at same
      obtain ⟨hops, last⟩ := same
      have shifted : Slot.shift (i.toNat * a.size) (a.trace path o)
          = Slot.shift (i'.toNat * a.size) (a.trace path' o') := Prod.ext hops last
      have firsts := congrArg Slot.first shifted
      simp only [Slot.first_shift] at firsts
      obtain ⟨index, -⟩ := Slot.index_eq (first_lt_within inner small)
        (first_lt_within within'' small') firsts
      rw [index] at shifted
      obtain ⟨rfl, rfl⟩ := ih within'' small small' (Slot.shift_inj shifted)
      exact ⟨by rw [BitVec.eq_of_toNat_eq index], rfl⟩
  | @byte i | @char i =>
    intro path' σ' o o' within' small small' same
    cases within'
    rename_i i'
    simp only [Ty.size, Ty.trace, Prod.mk.injEq, true_and] at small small' same
    have index : i.toNat = i'.toNat := by omega
    exact ⟨by rw [BitVec.eq_of_toNat_eq index], by omega⟩
  | @fst τ σ τs _ path inner ih =>
    intro path' σ' o o' within' small small' same
    cases within' with
    | fst within'' =>
      obtain ⟨rfl, rfl⟩ := ih within'' small small' same
      exact ⟨rfl, rfl⟩
    | snd within'' =>
      have lt := first_lt_within inner small
      have firsts := congrArg Slot.first same
      simp only [Ty.trace, Values.trace, Slot.first_shift] at firsts
      omega
  | @snd τ σ τs _ path inner ih =>
    intro path' σ' o o' within' small small' same
    cases within' with
    | fst within'' =>
      have lt := first_lt_within within'' small'
      have firsts := congrArg Slot.first same
      simp only [Ty.trace, Values.trace, Slot.first_shift] at firsts
      omega
    | snd within'' =>
      simp only [Ty.trace, Values.trace] at same ih
      obtain ⟨rfl, rfl⟩ := ih within'' small small' (Slot.shift_inj same)
      exact ⟨rfl, rfl⟩
  | @entry a σ n _ i path _ inner ih =>
    intro path' σ' o o' within' small small' same
    cases within' with
    | @entry _ _ _ _ i' _ _ within'' =>
      simp only [Ty.trace] at same
      have firsts := congrArg Slot.first same
      simp only [Slot.first_shift] at firsts
      obtain ⟨index, -⟩ := Slot.index_eq (first_lt_within inner small)
        (first_lt_within within'' small') firsts
      rw [index] at same
      obtain ⟨rfl, rfl⟩ := ih within'' small small' (Slot.shift_inj same)
      exact ⟨by rw [BitVec.eq_of_toNat_eq index], rfl⟩
  | @alt τs _ _ i τ σ path get inner ih =>
    intro path' σ' o o' within' small small' same
    cases within' with
    | @alt _ _ _ i' τ' _ _ get' within'' =>
      simp only [Ty.trace, traceAlt_get τs i get, traceAlt_get τs i' get'] at same
      have firsts := congrArg Slot.first (Slot.shift_inj same)
      simp only [Slot.first_shift] at firsts
      have lt := first_lt_within inner small
      have lt' := first_lt_within within'' small'
      rcases Nat.lt_trichotomy i i' with before | rfl | after
      · have := size_take_add_le_take τs i i' before get
        omega
      · obtain rfl : τ = τ' := Option.some.inj (get.symm.trans get')
        obtain ⟨rfl, rfl⟩ := ih within'' small small' (Slot.shift_inj (Slot.shift_inj same))
        exact ⟨rfl, rfl⟩
      · have := size_take_add_le_take τs i' i after get'
        omega

end Ty

namespace Shape

mutual
/-- The hops to the word at an offset of the value at the end of a way
into a structure, and the offset after the last.  A way that does not fit
the shape ends where it stops fitting. -/
def trace : Shape → List Step → Nat → Slot.Trace
  | .value τ, path, o => τ.trace path o
  | .map _ rest, .key ws :: path, o =>
    let t := rest.trace path o
    (⟨ws, 0⟩ :: t.1, t.2)
  | .prod a _, .fst :: path, o => a.trace path o
  | .prod a b, .snd :: path, o => Slot.shift a.span (b.trace path o)
  | .list e, .item i :: path, o =>
    let t := Slot.shift (i.toNat * e.span) (e.trace path o)
    (⟨[], 0⟩ :: t.1, t.2)
  | .sum alts, .alt i :: path, o => Slot.shift 1 (traceAlts alts i path o)
  | _, _, o => ([], o)

/-- `trace` into the alternative at an index of some laid out one after
the other. -/
def traceAlts : List Shape → Nat → List Step → Nat → Slot.Trace
  | [], _, _, o => ([], o)
  | a :: _, 0, path, o => a.trace path o
  | a :: as, i + 1, path, o => Slot.shift a.span (traceAlts as i path o)
end

/-- A way from a structure of a shape to a value of a type: to a value it
holds, or past a hash into one (`Ty.Within`). -/
inductive Reaches : Shape → List Step → Ty → Prop
  | value (τ : Ty) : Reaches (.value τ) [] τ
  | inside {τ σ : Ty} {path : List Step} : τ.Within path σ → Reaches (.value τ) path σ
  | key {κ : Ty} {rest : Shape} {ws : List U256} {path : List Step} {τ : Ty} :
    Reaches rest path τ → Reaches (.map κ rest) (.key ws :: path) τ
  | fst {a b : Shape} {path : List Step} {τ : Ty} :
    Reaches a path τ → Reaches (.prod a b) (.fst :: path) τ
  | snd {a b : Shape} {path : List Step} {τ : Ty} :
    Reaches b path τ → Reaches (.prod a b) (.snd :: path) τ
  | count {e : Shape} : Reaches (.list e) [] .u256
  | item {e : Shape} {i : U256} {path : List Step} {τ : Ty} :
    Reaches e path τ → Reaches (.list e) (.item i :: path) τ
  | tag {alts : List Shape} : Reaches (.sum alts) [] .u256
  | alt {alts : List Shape} {i : Nat} {a : Shape} {path : List Step} {τ : Ty} :
    alts[i]? = some a → Reaches a path τ → Reaches (.sum alts) (.alt i :: path) τ

private theorem u256_size : Ty.u256.size = 1 := rfl

/-- An alternative's trace is its own moved past the alternatives before
it. -/
theorem traceAlts_get {path : List Step} {o : Nat} :
    (alts : List Shape) → (i : Nat) → {a : Shape} → alts[i]? = some a →
      traceAlts alts i path o = Slot.shift (spans (alts.take i)) (a.trace path o)
  | [], _, _, get => by simp at get
  | b :: _, 0, _, get => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at get
    subst get
    simp [traceAlts, spans, Slot.shift_zero]
  | b :: as, i + 1, a, get => by
    simp only [List.getElem?_cons_succ] at get
    simp only [traceAlts, traceAlts_get as i get, Slot.shift_shift, List.take_succ_cons, spans]

/-- The alternatives before one and the one itself take no more slots than
all of them. -/
theorem spans_take_add_le : (alts : List Shape) → (i : Nat) → {a : Shape} → alts[i]? = some a →
    spans (alts.take i) + a.span ≤ spans alts
  | [], _, _, get => by simp at get
  | b :: _, 0, _, get => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at get
    subst get
    simp [spans]
  | b :: as, i + 1, a, get => by
    simp only [List.getElem?_cons_succ] at get
    have := spans_take_add_le as i get
    simp only [List.take_succ_cons, spans]
    omega

/-- An alternative ends where a later one begins, or before. -/
theorem spans_take_add_le_take : (alts : List Shape) → (i j : Nat) → i < j → {a : Shape} →
    alts[i]? = some a → spans (alts.take i) + a.span ≤ spans (alts.take j)
  | [], _, _, _, _, get => by simp at get
  | b :: _, 0, j + 1, _, _, get => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at get
    subst get
    simp [spans]
  | b :: as, i + 1, j + 1, lt, a, get => by
    simp only [List.getElem?_cons_succ] at get
    have := spans_take_add_le_take as i j (by omega) get
    simp only [List.take_succ_cons, spans]
    omega

/-- A word of a value a structure holds is among the structure's slots, or
past a hash of its first slot. -/
theorem first_lt {S : Shape} {path : List Step} {τ : Ty} (reaches : S.Reaches path τ)
    {o : Nat} (within : o < τ.size) : Slot.first (S.trace path o) < S.span := by
  induction reaches with
  | value τ => simp only [trace, Ty.trace_nil, Slot.first]; exact within
  | inside inner => simp only [trace, span]; exact Ty.first_lt_within inner within
  | key => simp [trace, Slot.first, span]
  | fst _ ih => simp only [trace, span]; have := ih within; omega
  | snd _ ih => simp only [trace, span, Slot.first_shift]; have := ih within; omega
  | count => simp only [trace, Slot.first, span]; rw [u256_size] at within; exact within
  | item _ _ => simp [trace, Slot.first, span]
  | tag => simp only [trace, Slot.first_nil, span]; rw [u256_size] at within; omega
  | @alt alts i a path τ get _ ih =>
    have := ih within
    have := spans_take_add_le alts i get
    simp only [trace, span, traceAlts_get alts i get, Slot.first_shift]
    omega

/-- Two words of values a structure holds with the same hops and offset are
the same word. -/
theorem trace_inj {S : Shape} {path : List Step} {τ : Ty} (reaches : S.Reaches path τ) :
    ∀ {path' : List Step} {τ' : Ty} {o o' : Nat}, S.Reaches path' τ' → o < τ.size →
      o' < τ'.size → S.trace path o = S.trace path' o' → path = path' ∧ o = o' := by
  induction reaches with
  | value τ =>
    intro path' τ' o o' reaches' _ within' same
    cases reaches' with
    | value =>
      simp only [trace, Ty.trace_nil, Prod.mk.injEq] at same
      exact ⟨rfl, same.2⟩
    | inside inner =>
      have hops := inner.hops o'
      simp only [trace, Ty.trace_nil] at same
      exact absurd (congrArg (·.1) same).symm hops
  | @inside τ σ path inner =>
    intro path' τ' o o' reaches' within within' same
    cases reaches' with
    | value =>
      have hops := inner.hops o
      simp only [trace, Ty.trace_nil] at same
      exact absurd (congrArg (·.1) same) hops
    | inside inner' => exact Ty.trace_inj_within inner inner' within within' same
  | @key κ rest ws path τ _ ih =>
    intro path' τ' o o' reaches' within within' same
    cases reaches' with
    | @key _ _ ws' path' _ reaches' =>
      simp only [trace, Prod.mk.injEq, List.cons.injEq, Slot.Hop.mk.injEq, and_true] at same
      obtain ⟨⟨rfl, hops⟩, last⟩ := same
      obtain ⟨rfl, rfl⟩ := ih reaches' within within' (Prod.ext hops last)
      exact ⟨rfl, rfl⟩
  | @fst a b path τ _ ih =>
    intro path' τ' o o' reaches' within within' same
    cases reaches' with
    | fst reaches' =>
      obtain ⟨rfl, rfl⟩ := ih reaches' within within' same
      exact ⟨rfl, rfl⟩
    | snd reaches' =>
      have lt := first_lt (by assumption) within
      have := congrArg Slot.first same
      simp only [trace, Slot.first_shift] at this
      omega
  | @snd a b path τ reaches ih =>
    intro path' τ' o o' reaches' within within' same
    cases reaches' with
    | fst reaches' =>
      have lt := first_lt reaches' within'
      have := congrArg Slot.first same
      simp only [trace, Slot.first_shift] at this
      omega
    | snd reaches' =>
      obtain ⟨rfl, rfl⟩ := ih reaches' within within' (Slot.shift_inj same)
      exact ⟨rfl, rfl⟩
  | count =>
    intro path' τ' o o' reaches' _ _ same
    cases reaches' with
    | count =>
      simp only [trace, Prod.mk.injEq] at same
      exact ⟨rfl, same.2⟩
    | item => simp [trace] at same
  | tag =>
    intro path' τ' o o' reaches' within _ same
    rw [u256_size] at within
    cases reaches' with
    | tag =>
      simp only [trace, Prod.mk.injEq] at same
      exact ⟨rfl, same.2⟩
    | alt get' _ =>
      have := congrArg Slot.first same
      simp only [trace, Slot.first_nil, Slot.first_shift] at this
      omega
  | @alt alts i a path τ get reaches ih =>
    intro path' τ' o o' reaches' within within' same
    cases reaches' with
    | tag =>
      rw [u256_size] at within'
      have := congrArg Slot.first same
      simp only [trace, Slot.first_nil, Slot.first_shift] at this
      omega
    | @alt _ i' a' path' _ get' reaches' =>
      simp only [trace, traceAlts_get alts i get, traceAlts_get alts i' get'] at same
      have firsts := congrArg Slot.first same
      simp only [Slot.first_shift] at firsts
      have lt := first_lt reaches within
      have lt' := first_lt reaches' within'
      rcases Nat.lt_trichotomy i i' with before | rfl | after
      · have := spans_take_add_le_take alts i i' before get
        omega
      · obtain rfl : a = a' := Option.some.inj (get.symm.trans get')
        obtain ⟨rfl, rfl⟩ := ih reaches' within within' (Slot.shift_inj (Slot.shift_inj same))
        exact ⟨rfl, rfl⟩
      · have := spans_take_add_le_take alts i' i after get'
        omega
  | @item e i path τ reaches ih =>
    intro path' τ' o o' reaches' within within' same
    cases reaches' with
    | count => simp [trace] at same
    | @item _ i' path' _ reaches' =>
      simp only [trace, Prod.mk.injEq, List.cons.injEq, true_and] at same
      obtain ⟨hops, last⟩ := same
      have shifted : Slot.shift (i.toNat * e.span) (e.trace path o)
          = Slot.shift (i'.toNat * e.span) (e.trace path' o') := Prod.ext hops last
      have lt := first_lt reaches within
      have lt' := first_lt reaches' within'
      have firsts := congrArg Slot.first shifted
      simp only [Slot.first_shift] at firsts
      have index : i.toNat = i'.toNat := by
        have pos : 0 < e.span := by omega
        have := congrArg (· / e.span) firsts
        simp only [Nat.add_comm _ (Slot.first _), Nat.add_mul_div_right _ _ pos,
          Nat.div_eq_of_lt lt, Nat.div_eq_of_lt lt', Nat.zero_add] at this
        exact this
      rw [index] at shifted
      obtain ⟨rfl, rfl⟩ := ih reaches' within within' (Slot.shift_inj shifted)
      exact ⟨by rw [BitVec.eq_of_toNat_eq index], rfl⟩

end Shape

namespace Layout

/-- Each ERC-7201 root begins on a 256-slot boundary. -/
theorem namespace_aligned (id : String) : namespaceSlot id % 256 = 0 := by
  unfold namespaceSlot
  exact Nat.mul_mod_left _ _

/-- Lookup depends only on the namespace, regardless of the size, number
or order of the other components. -/
theorem For.namespace_base {roots : List FieldDecl} {named fits apart}
    {root : FieldDecl} (mem : root ∈ roots) :
    (For.namespaced roots named fits apart).layout.base? root =
      some (namespaceSlot root.name) := by
  change ((namespaceRoots roots).find? (·.decl = root)).map (·.base) = _
  clear named fits apart
  induction roots with
  | nil => cases mem
  | cons f fs ih =>
    by_cases h : f = root
    · subst f
      simp [namespaceRoots]
    · have rest : root ∈ fs := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
      simpa [namespaceRoots, h] using ih rest

/-- An unannotated root has a stable namespace even among pinned roots. -/
theorem For.inferred_default {roots : List FieldDecl} {pins : List Placed}
    {ok} {root : FieldDecl} (mem : root ∈ roots)
    (free : pins.find? (·.decl = root) = none) :
    (For.inferred roots pins ok).layout.base? root =
      some (namespaceSlot root.name) := by
  change ((requested roots pins).find? (·.decl = root)).map (·.base) = _
  clear ok
  induction roots with
  | nil => cases mem
  | cons f fs ih =>
    by_cases h : f = root
    · subst f
      simp [requested, free]
    · have rest : root ∈ fs := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
      simpa [requested, h] using ih rest

/-- Composing new handlers with a component preserves each original slot,
including slots reserved for declarations which have no handler yet. -/
theorem For.extend_base {roots : List FieldDecl} {pins : List Placed}
    {base : Layout} (e : Extension base roots pins) {root : FieldDecl} {n : Nat}
    (old : base.base? root = some n) :
    (For.extend base e).layout.base? root = some n := by
  simp only [base?] at old
  change ((base.placed ++ e.extra.layout.placed).find? (·.decl = root)).map (·.base) = _
  rw [List.find?_append]
  cases h : base.placed.find? (·.decl = root) <;> simp [h] at old ⊢
  exact old

/-- Of roots a layout places, two that are not apart are the same root. -/
theorem same_of_not_apart (l : Layout) {p p' : Placed} (mem : p ∈ l.placed)
    (mem' : p' ∈ l.placed) (overlap : ¬ p.Apart p') : p = p' := by
  have general : ∀ (ps : List Placed), ps.Pairwise Placed.Apart → p ∈ ps → p' ∈ ps → p = p' := by
    intro ps
    induction ps with
    | nil => intro _ mem; cases mem
    | cons q qs ih =>
      intro apart mem mem'
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp apart
      rcases List.mem_cons.mp mem with rfl | rest
      · rcases List.mem_cons.mp mem' with rfl | rest'
        · rfl
        · exact absurd (head p' rest') overlap
      · rcases List.mem_cons.mp mem' with rfl | rest'
        · exact absurd (head p rest).symm overlap
        · exact ih tail rest rest'
  exact general l.placed l.apart mem mem'

/-- A word of storage a layout keeps: a root it places, a way from the root
to a value, and a word of the value. -/
structure Keeps (l : Layout) (p : Placed) (path : List Step) (offset : Nat) : Prop where
  placed : p ∈ l.placed
  reaches : ∃ τ, p.decl.shape.Reaches path τ ∧ offset < τ.size

end Layout

namespace Placed

/-- The hops to a word of storage from a root's base, and the offset
after the last. -/
def trace (p : Placed) (path : List Step) (offset : Nat) : Slot.Trace :=
  p.decl.shape.trace path offset

/-- The slot of a word of storage under a placed root. -/
def slot (hash : List U256 → U256) (p : Placed) (path : List Step) (offset : Nat) : U256 :=
  Slot.of hash p.base (p.trace path offset)

/-- Every input hashed on the way to a word, with the offset used after
it, is one of `used`. -/
def Hashes (hash : List U256 → U256) (used : Slot.Footprint) (p : Placed)
    (path : List Step) (offset : Nat) : Prop :=
  Slot.Used hash (used p.decl.region) (BitVec.ofNat 256 p.base) (p.trace path offset).1.reverse
    (p.trace path offset).2

end Placed

namespace Layout

variable {hash : List U256 → U256} {used : Slot.Footprint}

/-- Separation recovers the root and the full trace, including any
additional hashes below a stored value. -/
theorem trace_injective (l : Layout) (sep : Hash.Separates hash used l)
    {p p' : Placed} (mem : p ∈ l.placed) (mem' : p' ∈ l.placed)
    (region : p.decl.region = p'.decl.region) {t u : Slot.Trace}
    (first : Slot.first t < p.decl.shape.span) (first' : Slot.first u < p'.decl.shape.span)
    (hashed : Slot.Used hash (used p.decl.region) (BitVec.ofNat 256 p.base) t.1.reverse t.2)
    (hashed' : Slot.Used hash (used p'.decl.region) (BitVec.ofNat 256 p'.base) u.1.reverse u.2)
    (same : Slot.of hash p.base t = Slot.of hash p'.base u) : p = p' ∧ t = u := by
  have bound := (l.fits p mem).1
  have bound' := (l.fits p' mem').1
  have small : l.Reserves p.decl.region ((BitVec.ofNat 256 p.base).toNat
      + Slot.bottom t.1.reverse t.2) := by
    rw [Slot.bottom_reverse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    exact ⟨p, mem, rfl, Nat.le_add_right _ _, Nat.add_lt_add_left first _⟩
  have small' : l.Reserves p.decl.region ((BitVec.ofNat 256 p'.base).toNat
      + Slot.bottom u.1.reverse u.2) := by
    rw [Slot.bottom_reverse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound']
    exact ⟨p', mem', region.symm, Nat.le_add_right _ _, Nat.add_lt_add_left first' _⟩
  rw [← region] at hashed'
  obtain ⟨bases, below⟩ := Slot.chain_inj sep hashed hashed' small small' same
  rw [Slot.bottom_reverse, Slot.bottom_reverse, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at bases
  have root : p = p' := by
    apply l.same_of_not_apart mem mem'
    rintro (differ | before | before | empty | empty)
    · exact differ region
    · unfold Placed.stop at before; omega
    · unfold Placed.stop at before; omega
    · omega
    · omega
  subst root
  obtain ⟨hops, last⟩ := below rfl
  exact ⟨rfl, Prod.ext (List.reverse_inj.mp hops) last⟩

/-- Two words of storage a layout keeps at the same slot of the same region
are the same word: the same root, the same way from it and the same offset.

The hash is assumed
to separate on the inputs hashed on the way to the two words. -/
theorem slot_injective (l : Layout) (sep : Hash.Separates hash used l)
    {p p' : Placed} {path path' : List Step} {offset offset' : Nat}
    (keeps : l.Keeps p path offset) (keeps' : l.Keeps p' path' offset')
    (region : p.decl.region = p'.decl.region)
    (hashed : p.Hashes hash used path offset) (hashed' : p'.Hashes hash used path' offset')
    (same : p.slot hash path offset = p'.slot hash path' offset') :
    p = p' ∧ path = path' ∧ offset = offset' := by
  obtain ⟨τ, reaches, inside⟩ := keeps.reaches
  obtain ⟨τ', reaches', inside'⟩ := keeps'.reaches
  obtain ⟨rfl, traces⟩ := l.trace_injective sep keeps.placed keeps'.placed region
    (Shape.first_lt reaches inside) (Shape.first_lt reaches' inside') hashed hashed' same
  obtain ⟨rfl, rfl⟩ := Shape.trace_inj reaches reaches' inside inside' traces
  exact ⟨rfl, rfl, rfl⟩

/-- Two words a layout keeps under the entries of two keys of a mapping, at
the same slot, are under the same key, of any type, when the words of both
keys fit (`Ty.Fits`): the slot hashes the key's words (`Ty.encode`), which
are distinct for distinct keys.  The premises are `slot_injective`'s. -/
theorem key_injective (l : Layout) (sep : Hash.Separates hash used l)
    {p : Placed} {before path path' : List Step} {κ : Ty} {k k' : κ.denote}
    {offset offset' : Nat} (fk : κ.Fits k) (fk' : κ.Fits k')
    (keeps : l.Keeps p (before ++ .key (κ.encode k) :: path) offset)
    (keeps' : l.Keeps p (before ++ .key (κ.encode k') :: path') offset')
    (hashed : p.Hashes hash used (before ++ .key (κ.encode k) :: path) offset)
    (hashed' : p.Hashes hash used (before ++ .key (κ.encode k') :: path') offset')
    (same : p.slot hash (before ++ .key (κ.encode k) :: path) offset
      = p.slot hash (before ++ .key (κ.encode k') :: path') offset') :
    k = k' ∧ path = path' ∧ offset = offset' := by
  obtain ⟨-, ways, rfl⟩ := slot_injective l sep keeps keeps' rfl hashed hashed' same
  simp only [List.append_cancel_left_eq, List.cons.injEq, Step.key.injEq] at ways
  exact ⟨Ty.encode_injective κ fk fk' ways.1, ways.2, rfl⟩

end Layout
end Omegyu
