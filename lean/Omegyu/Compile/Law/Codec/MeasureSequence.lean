import Omegyu.Compile.Law.Codec.MeasureArray

/-!
# Sizes of products and repeated components

The ABI head of a dynamic component consists of one offset in the
parent. Its own head and tail are counted by the recursive call. Hash
inputs are consecutive sequences without offsets.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

variable {fmt : Format} {a : Ty} {ts : List Ty}

theorem Format.static_sequence (fmt : Format) (fixed : a.dynamic = false) (xs : List a.denote) :
    fmt.sequence a xs = xs.length * a.size := by
  induction xs with
  | nil => simp [sequence]
  | cons x xs ih =>
    simp only [sequence, List.map_cons, List.sum_cons, List.length_cons,
      fmt.static_words fixed x, Nat.succ_mul] at ih ⊢
    omega

theorem Format.dynamic_sequence (dyn : a.dynamic = true) (xs : List a.denote) :
    Format.abi.sequence a xs = xs.length + tailsOf a xs := by
  induction xs with
  | nil => simp [sequence, tailsOf]
  | cons x xs ih =>
    simp only [sequence, List.map_cons, List.sum_cons, List.length_cons,
      words, Ty.headSize, dyn, ↓reduceIte, tailsOf] at ih ⊢
    omega

theorem Format.array_words (fmt : Format) (a : Ty) (xs : List a.denote) :
    fmt.words (.array a) xs = fmt.header + fmt.sequence a xs := by
  cases fmt with
  | abi =>
    simp only [words, Ty.headSize, Ty.dynamic, ↓reduceIte, tailWords,
      length_abi_array, header]
    cases dyn : a.dynamic
    · rw [static_sequence _ dyn]; simp; omega
    · rw [dynamic_sequence dyn]; simp; omega
  | key => simp [words, Ty.encode, header, sequence, List.length_flatMap, Nat.add_comm]; rfl
  | topic => simp [words, Ty.inPlace, header, sequence, List.length_flatMap]; rfl

theorem measure_array (ih : MeasureLaw fmt a) : MeasureLaw fmt (.array a) := by
  intro xs
  rw [measure, Format.array_words]
  refine measure_buffer (held := ArrayAt a xs) (L := xs.length) _
    (fun _ _ _ _ h => ⟨h.1, h.header⟩) ?_
  cases dyn : a.dynamic
  · rw [Format.static_sequence _ dyn]
    exact measure_static_array dyn _ _ _
  · exact measure_dynamic_array dyn ih xs

theorem measure_each (ih : MeasureLaw fmt a) (xs : List a.denote) (k : Nat) :
    Measures (eachOut (fun _ => measure fmt a) a.size k xs.length)
      (fun M lo heap => LeavesSeq M lo heap a xs) (fmt.sequence a xs) := by
  induction xs generalizing k with
  | nil =>
    intro c post ws at_ ls B lo use g pre _ _ _ dest eval cont
    refine (cont at_ g (.refl _) dest).mono fun _ _ d => d.weaken ?_
    intro s m hp
    obtain ⟨pos, high, _⟩ := eval s m hp
    simp only [Measured, Format.sequence, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero]
    exact ⟨hp, high, pos⟩
  | cons x xs rest =>
    exact (ih x).seq a.size (rest (k + 1))

theorem measure_vector {n : Nat} {pos : 0 < n} (ih : MeasureLaw fmt a) :
    MeasureLaw fmt (.vector a n pos) := by
  rintro ⟨xs, len⟩
  rw [measure]
  cases dyn : a.dynamic
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Format.static_words _ (show (Ty.vector a n pos).dynamic = false from dyn)]
    exact Measures.fixed _ _
  · simp only [↓reduceIte]
    have one := measure_each ih xs 0
    rw [len] at one
    have step := (Measures.fixed (fun _ _ _ _ => True) (fmt.offset true)).seq 0 one
    refine step.adjust ?_
    intro M lo heap ls held
    refine ⟨⟨trivial, leavesSeq_of xs _ held.2⟩, ?_⟩
    cases fmt with
    | abi =>
      simp only [Format.words, Ty.headSize, Ty.dynamic, dyn, ↓reduceIte,
        tailWords_dynamic (show (Ty.vector a n pos).dynamic = true from dyn),
        length_abi_vector a n pos dyn, Format.offset, Format.dynamic_sequence dyn, len]
    | key =>
      simp [Format.words, Ty.encode, Format.offset, Format.sequence, List.length_flatMap]; rfl
    | topic =>
      simp [Format.words, Ty.inPlace, Format.offset, Format.sequence, List.length_flatMap]; rfl

def Format.members (fmt : Format) (ts : List Ty) (xs : Values ts) : Nat :=
  match fmt with
  | .abi => (Values.encode ts xs).length
  | .key => (Values.words ts xs).length
  | .topic => (Values.inPlace ts xs).length

def MeasureMembersLaw (fmt : Format) (ts : List Ty) : Prop :=
  ∀ xs : Values ts, Measures (measureMembers fmt ts) (fun M lo heap => LeavesAll M lo heap ts xs)
    (fmt.members ts xs)

theorem measure_nil : MeasureMembersLaw fmt [] := by
  intro xs
  have empty : fmt.members [] xs = 0 := by cases fmt <;> rfl
  rw [empty]
  exact Measures.fixed _ 0

theorem measure_cons (one : MeasureLaw fmt a) (more : MeasureMembersLaw fmt ts) :
    MeasureMembersLaw fmt (a :: ts) := by
  rintro ⟨x, xs⟩
  refine ((one x).seq a.size (more xs)).adjust fun _ _ _ _ h => ⟨h, ?_⟩
  cases fmt <;>
    simp only [Format.members, Format.words, Values.words, Values.inPlace, Values.encode,
      List.length_append, length_heads, length_tails, headSize_cons, tailsAll] <;> omega

theorem measure_tuple {ns : List String} (ih : MeasureMembersLaw fmt ts) :
    MeasureLaw fmt (.tuple ts ns) := by
  intro xs
  refine ((Measures.fixed (fun _ _ _ _ => True) (fmt.offset (Values.dynamic ts))).seq 0
    (ih xs)).adjust fun _ _ _ _ h => ⟨⟨trivial, h⟩, ?_⟩
  cases fmt with
  | abi =>
    cases dyn : Values.dynamic ts
    · rw [Format.static_words _ (show (Ty.tuple ts ns).dynamic = false from dyn)]
      simp [Format.offset, Format.members, Values.encode_of_static ts xs dyn,
        Values.length_words ts xs dyn, Ty.size]
    · simp only [Format.words, Ty.headSize, Ty.dynamic, dyn, ↓reduceIte,
        tailWords_dynamic (show (Ty.tuple ts ns).dynamic = true from dyn),
        length_abi_tuple, Format.offset, Format.members, Values.encode,
        List.length_append, length_heads, length_tails]
  | key | topic => simp [Format.words, Format.offset, Format.members, Ty.encode, Ty.inPlace]

theorem measure_sum {ns : List String} {label : String} (ih : MeasureMembersLaw fmt ts) :
    MeasureLaw fmt (.sum ts ns label) := by
  intro v
  refine ((Measures.fixed (fun _ _ _ _ => True) (fmt.offset (Values.dynamic ts) + 1)).seq 1
    (ih (Choice.spread ts v))).adjust ?_
  rintro _ _ _ _ ⟨⟨_, few⟩, held⟩
  refine ⟨⟨trivial, by simpa only [List.drop_one] using held⟩, ?_⟩
  cases fmt with
  | abi =>
    cases dyn : Values.dynamic ts
    · rw [Format.static_words _ (show (Ty.sum ts ns label).dynamic = false from dyn)]
      simp [Format.offset, Format.members, Values.encode_of_static ts _ dyn,
        Values.length_words ts _ dyn, Ty.size, Ty.tagWords_one few]
    · simp only [Format.words, Ty.headSize, Ty.dynamic, dyn, ↓reduceIte,
        tailWords_dynamic (show (Ty.sum ts ns label).dynamic = true from dyn),
        length_abi_sum ts ns label few, Format.offset, Format.members, Values.encode,
        List.length_append, length_heads, length_tails]
      omega
  | key | topic =>
    simp [Format.words, Format.offset, Format.members, Ty.encode, Ty.inPlace, Ty.tagWords_one few]

end Omegyu.Compile.Codec
