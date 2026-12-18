import Omegyu.Compile.Law.Lower.LiteralArray
import Omegyu.Compile.Law.Lower.Text

/-!
# Compound literals

Tuple fields, fixed array elements and sum alternatives are built in
order. A dynamic array stores its elements as they become available.
The output width follows from successful construction at every type.

Isolated mutations with the proof unchanged. The controls passed.

| Change | Rejected by |
|---|---|
| Reverse the order of fixed array elements | `builds_each` |
| Increment the tag of a sum constant | `builds_sum` |
| Place the first field after the rest | `builds_all` |
| Shift each array store an element ahead or advance twice | `LiteralArray.fill` |
| Add one to the count or omit the header from the reservation | `LiteralArray.array` |
| Increment the byte length or pack the bytes backwards | `builds_text` |
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- A fixed sequence of values, including the empty suffix. -/
def Sequence (lo : Nat) (a : Ty) (xs : List a.denote) (m : Ir.Machine) (ws : List U256) : Prop :=
  ws.length = xs.length * a.size ∧ ∀ i (lt : i < xs.length),
    Leaves m.memory lo m.heap a xs[i] ((ws.drop (i * a.size)).take a.size)

theorem builds_each (c : Ir.Context) (lo : Nat) (a : Ty) (xs : List a.denote)
    (one : ∀ x, Builds c lo (constant a x) (Literal lo a x)) :
    Builds c lo (constantEach (constant a) xs) (Sequence lo a xs) := by
  induction xs with
  | nil =>
    exact Builds.words [] (fun _ => ⟨by simp, fun _ lt => nomatch lt⟩)
  | cons x xs ih =>
    refine Builds.append (one x) ih ?_
    rintro m m' left right grown first ⟨len, rest⟩
    have width := Leaves.length a x left first
    refine ⟨?_, ?_⟩
    · rw [List.length_append, width, len, List.length_cons, Nat.succ_mul, Nat.add_comm]
    intro i lt
    cases i with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.take_left' width, List.getElem_cons_zero]
      exact grown.retains _ _ _ _ first
    | succ i =>
      rw [Nat.succ_mul, Nat.add_comm (i * a.size), ← List.drop_drop, List.drop_left' width]
      exact rest i (Nat.lt_of_succ_lt_succ lt)

theorem builds_vector (c : Ir.Context) (lo : Nat) (a : Ty) (n : Nat) (pos : 0 < n)
    (xs : (Ty.vector a n pos).denote) (one : ∀ x, Builds c lo (constant a x) (Literal lo a x)) :
    Builds c lo (constant (.vector a n pos) xs) (Literal lo (.vector a n pos) xs) := by
  intro post use g pre stable heap oom cont
  refine builds_each c lo a xs.1 one use g pre stable heap oom fun ws g₁ le reads =>
    (cont ws g₁ le reads).mono fun _ _ does => does.weaken ?_
  rintro s m ⟨old, hp, grown, width, each⟩
  rw [xs.2] at width
  exact ⟨old, hp, grown, width, each⟩

theorem builds_sum (c : Ir.Context) (lo : Nat) (τs : List Ty) (ns : List String) (l : String)
    (v : Choice τs)
    (members : Builds c lo (constantAll τs (Choice.spread τs v))
      (Literal lo (.tuple τs) (Choice.spread τs v))) :
    Builds c lo (constant (.sum τs ns l) v) (Literal lo (.sum τs ns l) v) := by
  intro post use g pre stable heap oom cont
  simp only [constant, sumOnly]
  refine Sat.bind (Sat.ite' (fun _ => Sat.throw') fun one => Sat.pure' ?_)
  refine members _ g pre stable heap oom fun ws g₁ le reads =>
    (cont _ g₁ le (Codec.Reads.cons.mpr ⟨Codec.Reads.lit _, reads⟩)).mono
      fun _ _ does => does.weaken ?_
  rintro s m ⟨old, hp, grown, each⟩
  have few := Ty.few_of_tagWords (Decidable.of_not_not one)
  exact ⟨old, hp, grown, ⟨rfl, few⟩, each⟩

mutual
/-- Every successfully lowered constant has its source value. -/
theorem builds_constant (c : Ir.Context) :
    (τ : Ty) → (lo : Nat) → (x : τ.denote) → Builds c lo (constant τ x) (Literal lo τ x)
  | .bytes, lo, x | .string, lo, x => builds_text c lo x
  | .array a, lo, xs => LiteralArray.array c lo a xs (builds_constant c a)
  | .vector a n pos, lo, xs => builds_vector c lo a n pos xs (builds_constant c a lo)
  | .tuple τs _, lo, xs => builds_all c τs lo xs
  | .sum τs ns l, lo, v => builds_sum c lo τs ns l v (builds_all c τs lo _)
  | .uint _, lo, x | .int _, lo, x | .address, lo, x | .bool, lo, x | .fixed _, lo, x
  | .wide _, lo, x => by
    simp only [constant]
    refine Builds.words _ ?_
    intro; rfl

theorem builds_all (c : Ir.Context) :
    (τs : List Ty) → (lo : Nat) → (xs : Values τs) →
      Builds c lo (constantAll τs xs) (Literal lo (.tuple τs) xs)
  | [], _, () => by
    refine Builds.words [] ?_
    intro; rfl
  | a :: as, lo, (x, xs) => by
    refine Builds.append (builds_constant c a lo x) (builds_all c as lo xs) ?_
    intro m m' left right grown first rest
    have width := Leaves.length a x left first
    refine ⟨?_, ?_⟩
    · rw [List.take_left' width]
      exact grown.retains _ _ _ _ first
    · rw [List.drop_left' width]
      exact rest
end

theorem Setting.literal_ok {S : Setting} {Γ : Pairs Ty.denote Words} {τ : Ty}
    (v : τ.denote) : S.ExprOk Γ (.const v) (.const v) := by
  intro g use P K tail ready below ok
  simp only [expr]
  refine (Builds.run (S := S) (P := P v) (R := K v) (builds_constant S.c τ S.floor v)
    below (fun ws g₁ le reads => (ok ws g₁ le reads).mono fun _ _ runs => runs v)).mono
      fun _ _ runs => runs.conv (fun _ hold => hold _ rfl) (fun _ _ => rfl)

end Omegyu.Compile.Sim
