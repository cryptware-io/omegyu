import Omegyu.Compile.Law.Codec.Static
import Omegyu.Compile.Law.Lower.Arguments

/-!
# Static values read, as the source reads them

`read_static`: what `Values.read` reads of static values from an offset of
data, the words there when they lie within the data.
`leaves_encode`: the words of a static value are leaves of it (`Leaves`),
wherever memory is; `encode_of_leaves`, conversely, its only leaves.
`pairsOf`: the source variables the values read become, each held in the
expressions the codec gives for it, with their `Each`, `Below` and `Env`.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

mutual
/-- Arrays occur only in dynamic types. -/
theorem sized_of_static : (τ : Ty) → τ.dynamic = false → τ.sized = true
  | .tuple τs _, static => sizedAll_of_static τs static
  | .sum τs _ _, static => sizedAll_of_static τs static
  | .vector a _ _, static => sized_of_static a static
  | .uint _, _ | .int _, _ | .address, _ | .bool, _ | .fixed _, _ | .wide _, _ => rfl
  | .bytes, static | .string, static | .array _, static => by cases static
theorem sizedAll_of_static : (τs : List Ty) → Values.dynamic τs = false →
    Values.sized τs = true
  | [], _ => rfl
  | τ :: τs, static => by
    rw [static_cons] at static
    show (τ.sized && Values.sized τs) = true
    rw [sized_of_static τ static.1, sizedAll_of_static τs static.2]
    rfl
end

/-- `Values.read` of static values of fewer than `2 ^ 256` bytes from an
offset `o` of data: the words from `o`, when they lie within the data. -/
theorem read_static (τs : List Ty) (static : Values.dynamic τs = false) (data : ByteArray)
    (o : Nat) (within : o ≤ data.size) (small : 32 * Values.size τs < 2 ^ 256)
    (vs : Values τs) :
    Values.read τs data o = some vs ↔ o + 32 * Values.size τs ≤ data.size ∧
      wordsFrom (dataWord data) o (Values.size τs) = Values.words τs vs := by
  have ws : bytesWords data o ((data.size - o) / 32) =
      wordsFrom (dataWord data) o ((data.size - o) / 32) := rfl
  have lenWords := Values.length_words τs vs static
  have split := wordsFrom_add (dataWord data) o (Values.size τs)
    ((data.size - o) / 32 - Values.size τs)
  simp only [Values.read, show ¬ data.size < o by omega, ↓reduceIte, ws]
  constructor
  · intro found
    obtain ⟨rest, eq⟩ := Values.decode_sound found
    rw [Values.encode_of_static τs vs static] at eq
    have len := congrArg List.length eq
    rw [length_wordsFrom, List.length_append, lenWords] at len
    refine ⟨by omega, ?_⟩
    rw [Nat.add_sub_cancel' (by omega)] at split
    rw [split] at eq
    exact (List.append_inj eq (by simp [lenWords])).1
  · rintro ⟨ends, eq⟩
    rw [Nat.add_sub_cancel' (by omega)] at split
    rw [split, eq, ← Values.encode_of_static τs vs static]
    exact Values.decode_encode τs vs _ (sizedAll_of_static τs static)
      (by rw [Values.encode_of_static τs vs static, lenWords]; omega)

/-- The words of the `i`th of values of `s` words each. -/
theorem chunk_flatMap {α : Type} (enc : α → List U256) (s : Nat)
    (len : ∀ x, (enc x).length = s) :
    (xs : List α) → (i : Nat) → (lt : i < xs.length) →
      ((xs.flatMap enc).drop (i * s)).take s = enc xs[i]
  | x :: xs, 0, _ => by simp [List.flatMap_cons, List.take_left' (len x)]
  | x :: xs, i + 1, lt => by
    have := chunk_flatMap enc s len xs i (by simp at lt; omega)
    rw [List.flatMap_cons, List.drop_append,
      List.drop_of_length_le (by rw [len x, Nat.succ_mul]; omega), List.nil_append, len x,
      show (i + 1) * s - s = i * s by rw [Nat.succ_mul]; omega]
    exact this

mutual
/-- The words of a static value are leaves of it, wherever memory is. -/
theorem leaves_encode {M : Ir.Memory} {lo heap : Nat} :
    (τ : Ty) → τ.dynamic = false → τ.tagsFit = true → (v : τ.denote) →
      Leaves M lo heap τ v (τ.encode v)
  | .tuple τs _, static, tags, vs => by
    exact leavesAll_encode τs static tags vs
  | .vector a n _, static, tags, ⟨xs, len⟩ => by
    have each := fun x => Ty.length_encode a x static
    refine ⟨?_, fun i lt => ?_⟩
    · show (xs.flatMap a.encode).length = n * a.size
      rw [List.length_flatMap, List.map_congr_left fun x _ => each x, List.map_const',
        List.sum_replicate_nat, len]
    · show Leaves M lo heap a xs[i] (((xs.flatMap a.encode).drop (i * a.size)).take a.size)
      rw [chunk_flatMap a.encode a.size each xs i lt]
      exact leaves_encode a static tags xs[i]
  | .sum τs _ _, static, tags, v => by
    simp only [Ty.tagsFit, Bool.and_eq_true, decide_eq_true_eq] at tags
    show ((Limbs.ofNat (Ty.tagWords τs.length) _ ++ _).head? = _ ∧ τs.length < 2 ^ 256) ∧
      LeavesAll M lo heap τs _ (Limbs.ofNat (Ty.tagWords τs.length) _ ++ _).tail
    rw [Ty.tagWords_one tags.1, Limbs.ofNat_one]
    exact ⟨⟨rfl, tags.1⟩, leavesAll_encode τs static tags.2 _⟩
  | .uint _, _, _, _ | .int _, _, _, _ | .address, _, _, _ | .bool, _, _, _
  | .fixed _, _, _, _ | .wide _, _, _, _ => rfl
  | .bytes, static, _, _ | .string, static, _, _ | .array _, static, _, _ => by cases static
/-- The words of static values are leaves of them. -/
theorem leavesAll_encode {M : Ir.Memory} {lo heap : Nat} :
    (τs : List Ty) → Values.dynamic τs = false → Values.tagsFit τs = true → (vs : Values τs) →
      LeavesAll M lo heap τs vs (Values.words τs vs)
  | [], _, _, () => rfl
  | τ :: τs, static, tags, (x, xs) => by
    rw [static_cons] at static
    simp only [Values.tagsFit, Bool.and_eq_true] at tags
    have parts := words_cons_take static.1 (Values.words (τ :: τs) (x, xs)) rfl
    refine ⟨?_, ?_⟩
    · rw [parts.1]
      exact leaves_encode τ static.1 tags.1 x
    · rw [parts.2]
      exact leavesAll_encode τs static.2 tags.2 xs
end

/-- Words whose chunks of `s` are the words of values in turn are the words
of the values. -/
theorem eq_flatMap {α : Type} (enc : α → List U256) (s : Nat) :
    (xs : List α) → (ws : List U256) → ws.length = xs.length * s →
    (∀ i (lt : i < xs.length), (ws.drop (i * s)).take s = enc xs[i]) → ws = xs.flatMap enc
  | [], ws, size, _ => by simpa using size
  | x :: xs, ws, size, chunks => by
    have first := chunks 0 (by simp)
    simp only [Nat.zero_mul, List.drop_zero, List.getElem_cons_zero] at first
    have rest := eq_flatMap enc s xs (ws.drop s)
      (by simp only [List.length_drop, size, List.length_cons, Nat.succ_mul]; omega)
      fun i lt => by
        have := chunks (i + 1) (by simp; omega)
        simpa [List.drop_drop, Nat.succ_mul, Nat.add_comm] using this
    rw [List.flatMap_cons, ← first, ← rest, List.take_append_drop]

mutual
/-- The leaves of a static value are its words, the converse of
`leaves_encode`. -/
theorem encode_of_leaves {M : Ir.Memory} {lo heap : Nat} :
    (τ : Ty) → τ.dynamic = false → (v : τ.denote) → (ws : List U256) →
      Leaves M lo heap τ v ws → ws = τ.encode v
  | .tuple τs _, static, vs, ws, leaves => by
    exact encodeAll_of_leaves τs static vs ws leaves
  | .vector a n _, static, ⟨xs, len⟩, ws, ⟨size, chunks⟩ => by
    show ws = xs.flatMap a.encode
    exact eq_flatMap a.encode a.size xs ws (by rw [size, len]) fun i lt =>
      encode_of_leaves a static xs[i] _ (chunks i lt)
  | .sum τs _ _, static, v, ws, ⟨⟨head, few⟩, rest⟩ => by
    show ws = Limbs.ofNat (Ty.tagWords τs.length) _ ++ _
    rw [Ty.tagWords_one few, Limbs.ofNat_one]
    cases ws with
    | nil => cases head
    | cons w ws =>
      simp only [List.head?_cons, Option.some.injEq] at head
      rw [head, encodeAll_of_leaves τs static _ ws rest]
      rfl
  | .uint _, _, _, _, leaves | .int _, _, _, _, leaves | .address, _, _, _, leaves
  | .bool, _, _, _, leaves | .fixed _, _, _, _, leaves | .wide _, _, _, _, leaves =>
    leaves
  | .bytes, static, _, _, _ | .string, static, _, _, _ | .array _, static, _, _, _ => by
    cases static
/-- The leaves of static values are their words. -/
theorem encodeAll_of_leaves {M : Ir.Memory} {lo heap : Nat} :
    (τs : List Ty) → Values.dynamic τs = false → (vs : Values τs) →
      (ws : List U256) → LeavesAll M lo heap τs vs ws → ws = Values.words τs vs
  | [], _, (), _, leaves => leaves
  | τ :: τs, static, (x, xs), ws, ⟨first, rest⟩ => by
    rw [static_cons] at static
    rw [← List.take_append_drop τ.size ws,
      encode_of_leaves τ static.1 x _ first,
      encodeAll_of_leaves τs static.2 xs _ rest]
    rfl
end

/-- Source variables of values, each held in the expressions given for it. -/
def pairsOf : (τs : List Ty) → List (List Ir.Expr) → Values τs → Pairs Ty.denote Words
  | τ :: τs, es :: ess, (v, vs) => ⟨τ, v, es⟩ :: pairsOf τs ess vs
  | _, _, _ => []

theorem each_pairsOf {Γ : Pairs Ty.denote Words} : (τs : List Ty) → (ess : List (List Ir.Expr)) →
    (vs : Values τs) → ess.length = τs.length → (∀ p ∈ pairsOf τs ess vs, p ∈ Γ) →
    Each Γ τs ess vs
  | [], [], (), _, _ => .nil
  | _ :: τs, _ :: ess, (_, vs), len, sub =>
    .cons (sub _ List.mem_cons_self)
      (each_pairsOf τs ess vs (by simpa using len) fun p mem => sub p (List.mem_cons_of_mem _ mem))
  | [], _ :: _, _, len, _ | _ :: _, [], _, len, _ => by simp at len

theorem below_pairsOf {n : Nat} : (τs : List Ty) → (ess : List (List Ir.Expr)) →
    (vs : Values τs) → (∀ es ∈ ess, Sim.Reads n es) → Below (pairsOf τs ess vs) n
  | [], _, _, _ => fun _ mem => by simp [pairsOf] at mem
  | _ :: _, [], _, _ => fun _ mem => by simp [pairsOf] at mem
  | _ :: τs, es :: ess, (_, vs), reads => by
    intro p mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact reads es List.mem_cons_self
    · exact below_pairsOf τs ess vs (fun es' mem' => reads es' (List.mem_cons_of_mem _ mem')) p mem

theorem env_pairsOf {c : Ir.Context} {ρ : Ir.Vars} {m : Ir.Machine} {lo : Nat} :
    (τs : List Ty) → Values.dynamic τs = false → Values.small τs = true →
    (ess : List (List Ir.Expr)) → (vs : Values τs) → Encodes c ρ τs ess vs →
    Sim.Env c (pairsOf τs ess vs) ρ m lo
  | [], _, _, _, _, _ => fun _ mem => by simp [pairsOf] at mem
  | _ :: _, _, _, [], _, enc => nomatch enc
  | τ :: τs, static, small, es :: ess, (v, vs), ⟨hes, rest⟩ => by
    rw [static_cons] at static
    rw [Values.small_cons] at small
    intro p mem
    rcases List.mem_cons.mp mem with rfl | mem
    · show Leaves m.memory lo m.heap τ v (es.map (·.eval c ρ))
      rw [hes]
      exact leaves_encode τ static.1 (τ.tagsFit_of_small small.1) v
    · exact env_pairsOf τs static.2 small.2 ess vs rest p mem

end Omegyu.Compile.Codec
