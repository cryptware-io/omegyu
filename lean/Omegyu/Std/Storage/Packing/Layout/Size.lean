import Omegyu.Std.Storage.Packing.Request.Law
import Omegyu.Std.Storage.Packing.Image.Law

/-!
# Comparing packed and unpacked values

At any input cursor a value consumes at most its native number of
words, counting side heads and any new words opened by inline data.
The bound composes across product and alternative boundaries.
-/

namespace Omegyu.Std.Packing

/-- An upper bound on additional words at every alignment. -/
def Growth (stop : Nat → Nat) (side words : Nat) : Prop :=
  ∀ p, slots (stop p) + side ≤ slots p + words

namespace Growth

variable {f g : Nat → Nat} {a b m n : Nat}

theorem direct (n : Nat) : Growth id n n := fun _ => Nat.le_refl _

theorem scalar (w : Fin 257) : Growth (fun p => Range.stop p w) 0 1 := by
  intro p
  rw [Nat.add_zero, slots_le_iff]
  exact (Request.Tight.scalar w p _).mp
    ⟨slots p * 256, (slots_le_iff _ _).mp (Nat.le_refl _), by simp; omega, by omega⟩

theorem seq (left : Growth f a m) (right : Growth g b n) :
    Growth (fun p => g (f p)) (a + b) (m + n) := by
  intro p
  have := left p
  have := right (f p)
  dsimp only
  omega

theorem overlay (left : Growth f a m) (right : Growth g b n) :
    Growth (fun p => max (f p) (g p)) (a + b) (m + n) := by
  intro p
  have := left p
  have := right p
  have l := left 0
  have r := right 0
  rw [show slots 0 = 0 from rfl] at l r
  dsimp only
  rcases Nat.le_total (f p) (g p) with h | h
  · rw [Nat.max_eq_right h]
    omega
  · rw [Nat.max_eq_left h]
    omega

theorem choice (payload : Growth f a m) (w : Fin 257) (count : Nat) :
    Growth (fun p => f (Range.stop p w)) a (Ty.tagWords count + m) := by
  intro p
  have := (scalar w).seq payload p
  unfold Ty.tagWords
  omega

theorem repeated {t : Ty} {f : Format t} (element : Growth f.stop f.side.size t.size)
    (n : Nat) : Growth (Vector.fields f n).stop (Values.size (Vector.fields f n).sides)
      (n * t.size) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact direct 0
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n * t.size)]
    exact element.seq ih

end Growth

mutual
theorem layout_growth : (t : Ty) → Growth (layout t).stop (layout t).side.size t.size
  | .uint n | .int n => Growth.scalar n
  | .bool => Growth.scalar 1
  | .address => Growth.scalar 160
  | .fixed n => Growth.scalar (Ty.fixedBits n)
  | .tuple ts _ => (layouts_growth ts).1
  | .sum ts ns label => by
    rw [layout, Fields.sum]
    split
    · split
      · exact (layouts_growth ts).2.choice ⟨_, ‹_›⟩ ts.length
      · exact Growth.direct _
    · exact Growth.direct _
  | .vector t n pos => by
    rw [layout]
    split
    · exact Growth.repeated (f := layout t) (layout_growth t) n
    · exact Growth.direct _
  | .bytes | .string | .array _ | .wide _ => Growth.direct _

theorem layouts_growth : (ts : List Ty) →
    Growth (layouts ts).stop (Values.size (layouts ts).sides) (Values.size ts) ∧
    Growth (layouts ts).largest (Values.size (layouts ts).sides) (Values.size ts)
  | [] => ⟨Growth.direct 0, Growth.direct 0⟩
  | t :: ts =>
    ⟨(layout_growth t).seq (layouts_growth ts).1, (layout_growth t).overlay (layouts_growth ts).2⟩
end

theorem layout_storage_le (t : Ty) : (layout t).storage.size ≤ t.size := by
  rw [Format.storage_size]
  simpa only [show slots 0 = 0 from rfl, Nat.zero_add] using layout_growth t 0

end Omegyu.Std.Packing
