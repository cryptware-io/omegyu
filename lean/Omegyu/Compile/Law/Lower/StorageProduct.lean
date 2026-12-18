import Omegyu.Compile.Law.Lower.StoragePair

/-!
# Stored records and sums

A tuple splits between its first member and the remaining members.
A sum splits after its tag. All alternatives participate in the layout,
including the zero representations of the inactive ones.
-/

namespace Omegyu.Compile.Sim

open LowerM

def StorageLaw (τ : Ty) : Prop := Fetches τ ∧ Saves τ

namespace StorageLaw

variable {τ : Ty} {ts : List Ty} {ns : List String} {label : String}

theorem word (fixed : τ.dynamic = false) (tags : τ.tagsFit = true)
    (load : ∀ r slot i use, loadValue r slot τ i use = loadWordsAt r slot i τ.size use)
    (store : ∀ r slot i ws rest, storeValue r slot τ i ws rest = storeWordsAt r slot i ws rest) :
    StorageLaw τ :=
  ⟨fetch_words fixed tags load, save_words fixed fun r slot i ws rest =>
    ⟨ws, store r slot i ws rest, fun _ => rfl⟩⟩

theorem empty : StorageLaw (.tuple [] ns) :=
  ⟨fetch_words rfl rfl (fun _ _ _ _ => rfl), save_words rfl fun _ _ _ _ _ =>
    ⟨[], rfl, fun len => (List.length_eq_zero_iff.mp len).symm⟩⟩

theorem values_static : ∀ (ts : List Ty) (xs : Values ts), Values.dynamic ts = false →
    Values.image ts xs = Image.row (Values.words ts xs)
  | [], _, _ => rfl
  | t :: ts, (x, xs), fixed => by
    obtain ⟨head, tail⟩ := Codec.static_cons.mp fixed
    rw [Values.image, Values.words, t.image_static x head, values_static ts xs tail,
      ← Image.pair_row, t.length_encode _ head]

theorem tuple_image (xs : Values ts) :
    (Ty.tuple ts ns).image xs = Values.image ts xs := by
  rw [Ty.image]
  split
  · rfl
  · next h => exact (values_static ts xs (Bool.eq_false_iff.mpr h)).symm

theorem tuple_parts : Parts (.tuple (τ :: ts) ns) τ (.tuple ts) := by
  rintro ⟨x, xs⟩
  refine ⟨x, xs, ?_, fun h => h, fun _ _ _ _ => Iff.rfl⟩
  rw [tuple_image, tuple_image, Values.image]

theorem cons (head : StorageLaw τ) (tail : StorageLaw (.tuple ts)) :
    StorageLaw (.tuple (τ :: ts) ns) := by
  refine ⟨tuple_parts.fetch head.1 tail.1 ?_, tuple_parts.save head.2 tail.2 ?_⟩
  · intro r slot i use
    rw [loadValue, loadValues]
    rfl
  · intro r slot i ws rest g Q sat
    rw [storeValue, storeValues]
    exact sat

theorem sum_image (x : Choice ts) (tags : ts.length < 2 ^ 256) :
    (Ty.sum ts ns label).image x = Image.pair
      (Image.row [BitVec.ofNat 256 (Choice.index ts x)]) 1
      (Values.image ts (Choice.spread ts x)) := by
  simp only [Ty.image, Ty.tagWords_one tags, Codec.Limbs.ofNat_one, List.length_singleton]
  split
  · rfl
  · next h =>
    rw [values_static ts _ (Bool.eq_false_iff.mpr h), ← Image.pair_row]
    rfl

theorem sum_parts (tags : ts.length < 2 ^ 256) :
    Parts (.sum ts ns label) .u256 (.tuple ts) := by
  intro x
  let tag := BitVec.ofNat 256 (Choice.index ts x)
  have enc : Ty.u256.encode tag = [tag] := congrArg (fun w => [w]) (BitVec.setWidth_eq tag)
  refine ⟨tag, Choice.spread ts x, ?_, fun h => ⟨trivial, h⟩, ?_⟩
  · rw [sum_image x tags, tuple_image, Ty.image_static _ _ rfl, enc]
    rfl
  · intro M lo heap ws
    change ((_ ∧ ts.length < 2 ^ 256) ∧ LeavesAll M lo heap ts _ ws.tail) ↔
      ws.take 1 = Ty.u256.encode tag ∧ LeavesAll M lo heap ts _ (ws.drop 1)
    rw [enc]
    cases ws <;> simp [tags, tag]

theorem sum (tags : ts.length < 2 ^ 256) (members : StorageLaw (.tuple ts)) :
    StorageLaw (.sum ts ns label) := by
  have tag : StorageLaw .u256 := word rfl rfl loadWord_eq (by intros; rfl)
  refine ⟨(sum_parts tags).fetch tag.1 members.1 ?_, (sum_parts tags).save tag.2 members.2 ?_⟩
  · intro r slot i use
    rfl
  · intro r slot i ws rest g Q sat
    rw [storeValue]
    cases ws with
    | nil => exact Sat.bind Sat.throw'
    | cons w ws =>
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero, oneWord, pure_bind]
      exact sat

end StorageLaw
end Omegyu.Compile.Sim
