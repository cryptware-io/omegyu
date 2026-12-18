import Omegyu.Std.Storage.Packing.Generic.Extent

/-!
# Emitted span of consecutive records

Unpinned records accumulate adjacent members in a single pass.
The pending group retains a direct fallback, so account for both
representations until the group is sealed.
-/

namespace Omegyu.Std.Packing.Generic

variable {P Q : Shape → Type 1} {α : Type} {s S} [Storable α s S]
variable {base n : Nat} {a : Append P} {g : Pending P} {b : Builder P}

private def Ordered (ranges : List Bits) (stop : Nat) : Prop :=
  (∀ a ∈ ranges, a.offset + a.width ≤ stop) ∧ ranges.reverse.Pairwise Bits.Apart

private theorem Ordered.push {ranges : List Bits} {p e : Nat} (h : Ordered ranges p)
    (le : p ≤ e) : Ordered (⟨p, e - p⟩ :: ranges) e := by
  constructor
  · intro a mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact Nat.le_of_eq (Nat.add_sub_of_le le)
    · exact Nat.le_trans (h.1 a old) le
  · rw [List.reverse_cons, List.pairwise_append]
    refine ⟨h.2, by simp, ?_⟩
    intro a ha b hb
    cases List.mem_singleton.mp hb
    exact .inl (h.1 _ (List.mem_reverse.mp ha))

private structure Pending.Ready (g : Pending P) (base : Nat) : Prop where
  bounded : g.Bounded base
  zero : g.ranges.isEmpty = true → g.stop = 0
  ordered : Ordered g.ranges g.stop
  fallback : g.append.Bounded (base + g.size)

private theorem Append.Bounded.ready (h : a.Bounded base) : (Generic.empty a).Ready base :=
  ⟨h.empty, fun _ => rfl, ⟨by simp [Generic.empty], .nil⟩, h⟩

private structure Builder.Ready (b : Builder P) (base : Nat) : Prop where
  bounded : b.Bounded base
  group : b.pending.Ready base
  fallback : b.direct.shape.span ≤ base + b.pending.size

private theorem Builder.Ready.finish (h : b.Ready base) :
    b.finish.shape.span ≤ base + slots b.pending.stop := by
  unfold Builder.finish
  split
  · exact h.bounded.direct ‹_›
  · unfold Pending.packed?
    simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq]
    split
    · next large =>
      exact Nat.le_trans h.fallback (Nat.add_le_add_left (Nat.le_of_lt large) _)
    · have checks : (∀ a ∈ b.pending.ranges.reverse,
          a.offset + a.width ≤ slots b.pending.stop * 256) ∧
          b.pending.ranges.reverse.Pairwise Bits.Apart :=
        ⟨fun a ha => Nat.le_trans (h.group.ordered.1 a (List.mem_reverse.mp ha))
          ((slots_le_iff _ _).mp (Nat.le_refl _)), h.group.ordered.2⟩
      rw [dite_eq_left checks]
      exact h.group.bounded.share _ _ _

private theorem Builder.Ready.seal (h : b.Ready base) :
    b.seal.Ready (base + slots b.pending.stop) ∧ b.seal.ranges.isEmpty = true := by
  unfold Builder.seal
  split
  · next fresh =>
    rw [h.group.zero fresh, show slots 0 = 0 from rfl, Nat.add_zero]
    exact ⟨h.group, fresh⟩
  · exact ⟨(Record.bounded h.finish).ready, rfl⟩

private theorem Pending.Ready.shared (h : g.Ready base)
    (H : (Ty → Type) → Type) (k : Binding α (select S H (codec α)))
    (side : Image.empty (layout k.ty).side = true) (name : String) :
    let next := (Column.shared H k side).attach g name g.stop
    next.Ready base ∧ next.pending.stop = (layout k.ty).stop g.stop := by
  have bound := h.bounded.shared H k side name g.stop
  have ordered := h.ordered.push ((layout k.ty).advance g.stop)
  dsimp only
  rw [Column.attach] at bound ⊢
  dsimp only at bound ⊢
  split at bound <;> rename_i choice
  · rw [ite_eq_left choice]
    simp only [Bool.and_eq_true] at choice
    have le := h.fallback (.value k.ty) (.field name .raw)
    rw [← span_of_beq choice.1.2, Nat.add_assoc] at le
    exact ⟨⟨bound, ⟨bound.pending, (fun bad => nomatch bad), ordered,
      Record.bounded le⟩, le⟩, rfl⟩
  · rw [ite_eq_right choice]
    have le := h.fallback s (.field name (StorageInfo.of α))
    rw [Nat.add_assoc] at le
    exact ⟨⟨bound, ⟨bound.pending, (fun bad => nomatch bad), ordered,
      Record.bounded le⟩, le⟩, rfl⟩

namespace Builder

/-- The open group and its completed prefix end within the bit budget. -/
private def Fits (b : Builder P) (p : Nat) : Prop :=
  ∃ base, b.Ready base ∧ base * 256 + b.pending.stop ≤ p

variable {b : Builder P} {p e : Nat}

private theorem Fits.start (p : Nat) : Fits Generic.start p := by
  have ready : Generic.start.pending.Ready 0 :=
    Append.Bounded.ready (fun _ _ => Nat.le_add_left _ _)
  exact ⟨0, ⟨⟨ready.bounded, fun _ => Nat.le_refl _⟩, ready, Nat.le_refl _⟩, Nat.zero_le _⟩

private theorem Fits.map (h : b.Fits p) (f : ∀ {σ}, P σ → Q σ) : (b.map f).Fits p := by
  obtain ⟨base, ready, hi⟩ := h
  have bound : (b.map f).pending.Bounded base :=
    ⟨fun fresh t info => ready.group.bounded.fresh fresh t info,
      fun block prefix_ info => ready.group.bounded.share block prefix_ info⟩
  exact ⟨base, ⟨⟨bound, ready.bounded.direct⟩,
    ⟨bound, ready.group.zero, ready.group.ordered, fun t info => ready.group.fallback t info⟩,
    ready.fallback⟩, hi⟩

private theorem Fits.shared (h : g.Ready base)
    (H : (Ty → Type) → Type) (k : Binding α (select S H (codec α)))
    (side : Image.empty (layout k.ty).side = true) (name : String)
    (lo : base * 256 + g.stop ≤ p) (hi : (layout k.ty).stop p ≤ e) :
    ((Column.shared H k side).attach g name g.stop).Fits e := by
  obtain ⟨ready, stop⟩ := h.shared H k side name
  refine ⟨base, ready, ?_⟩
  rw [stop, Nat.add_comm, ← (layout_tight k.ty).shift, Nat.add_comm g.stop]
  exact Nat.le_trans ((layout_tight k.ty).monotone lo) hi

private theorem Fits.separate (h : g.Ready base) (fresh : g.ranges.isEmpty = true)
    (t : Shape) (info : StorageInfo t) (field : ∀ {σ}, Location σ t → Field σ α)
    (name : String) (hi : (base + t.span) * 256 ≤ e) :
    ((Column.separate t info field).attach g name 0).Fits e := by
  let c : Column α := .separate t info field
  have le : (c.attach g name 0).direct.shape.span ≤ base + t.span :=
    h.bounded.fresh fresh t (.field name info)
  have ready := (Record.bounded le).ready
  refine ⟨base + t.span, ⟨⟨ready.bounded, ?_⟩, ready, ?_⟩, ?_⟩
  · intro _
    exact Nat.le_trans le (Nat.le_add_right _ _)
  · exact le
  · change (base + t.span) * 256 + 0 ≤ e
    rwa [Nat.add_zero]

private theorem word_before (base stop q : Nat) (w : Fin 257)
    (lo : base * 256 + stop ≤ q) (aligned : q % 256 + w.val ≤ 256)
    (fresh : stop % 256 = 0 ∨ 256 < stop % 256 + w.val) :
    (base + slots stop) * 256 ≤ q := by
  have round : slots (base * 256 + stop) = base + slots stop := by unfold slots; omega
  rw [← round, ← Nat.le_div_iff_mul_le (by decide), slots_le_iff]
  omega

private theorem Fits.atom (h : b.Fits p) (α : Type) {s S} [Storable α s S] (name : String)
    (room : Plan.Fits [] (Column.of α).space p e) : (b.atom α name).Fits e := by
  obtain ⟨base, ready, end_⟩ := h
  obtain ⟨a, ⟨lo, aligned, legal, _⟩, hi⟩ := room
  have enough := Nat.le_trans (((Column.of α).space.tight _ _).mp legal) hi
  have after := Nat.le_trans end_ lo
  have clear := ready.seal.2
  unfold Builder.atom
  cases col : Column.of α with
  | separate t info field =>
    rw [col] at aligned enough
    change a.start % 256 + 256 ≤ 256 at aligned
    change a.start + t.span * 256 ≤ e at enough
    apply Fits.separate ready.seal.1 clear t info field name
    rw [Nat.add_mul]
    have le := word_before base b.pending.stop a.start 256 after aligned (by
      change _ ∨ 256 < _ + 256
      omega)
    exact Nat.le_trans (Nat.add_le_add_right le _) enough
  | shared H k side =>
    rw [col] at aligned enough
    change a.start % 256 + (firstWidth k.ty).val ≤ 256 at aligned
    change (layout k.ty).stop a.start ≤ e at enough
    cases b
    dsimp only
    split
    · next new =>
      simp only [Bool.or_eq_true, decide_eq_true_eq] at new
      have start := Fits.shared ready.seal.1 H k side name (p := a.start)
        (by rw [ready.seal.1.zero clear, Nat.add_zero]; exact word_before _ _ _ _ after aligned new)
        enough
      rw [ready.seal.1.zero clear] at start
      exact start
    · exact Fits.shared ready.group H k side name after enough

private theorem Fits.project (h : b.Fits p) (f : ∀ {σ}, P σ → Q σ) :
    (traversal.map b f).Fits p := h.map f

private theorem Fits.extend {α S} (h : b.Fits p) (name : String) (cs : Components α S)
    (room : Plan.Room [] cs p e) : (traversal.extend b name cs).Fits e := by
  induction cs generalizing P p e name with
  | @inline α S k =>
    letI : Storable α (.value k.ty) S :=
      ⟨{ ofShape := k.decode, store := fun r => k.bind (.direct r),
         components := some (.inline k) }⟩
    rw [Traversal.extend, Traversal.component]
    apply Fits.project
    apply h.atom α name
    rw [Plan.Room] at room
    change Plan.Fits [] (if side : Image.empty (layout k.ty).side = true then
      Column.shared S k side else Column.direct α).space p e
    split
    · next side => rwa [ite_eq_left side] at room
    · next side => rwa [ite_eq_right side] at room
  | @root α S t info read store =>
    letI : Storable α t S := ⟨{ ofShape := read, store, info }⟩
    rw [Traversal.extend, Traversal.component]
    apply Fits.project
    exact h.atom α name room
  | product _ _ l r =>
    obtain ⟨mid, left, right⟩ := room
    rw [Traversal.extend]
    apply Fits.project
    exact r (l h name left) name right
  | assemble _ _ _ _ ih | copied _ _ ih =>
    rw [Traversal.extend]
    apply Fits.project
    exact ih h name room
  | field key _ ih => exact ih h (name ++ "." ++ key) room

/-- Use the same capacity specification for the single-pass builder.
No explicit intervals need to be reserved. -/
def Realizes (b : Builder P) (d : Plan.Demand) : Prop :=
  d.pins = [] ∧ ∀ e, d.room [] e → b.Fits e

variable {d : Plan.Demand}

theorem Realizes.start : Realizes Generic.start Plan.Demand.empty :=
  ⟨rfl, fun e _ => Fits.start e⟩

theorem Realizes.map (h : b.Realizes d) (f : ∀ {σ}, P σ → Q σ) :
    (b.map f).Realizes d :=
  ⟨h.1, fun e room => (h.2 e room).map f⟩

theorem Realizes.add (h : b.Realizes d) (α : Type) {s S} [Storable α s S] (name : String) :
    (traversal.add b α name).Realizes (d.add α .auto) := by
  refine ⟨h.1, ?_⟩
  intro e room
  unfold Plan.Demand.add at room
  dsimp only at room
  obtain ⟨p, before, fit⟩ := room
  have first := h.2 p before
  unfold Traversal.add
  dsimp only
  split
  · next expand =>
    rw [ite_eq_left expand] at fit
    apply Fits.project
    exact first.extend name _ fit
  · next single =>
    rw [ite_eq_right single] at fit
    exact first.atom α name fit

/-- The physical prefix, final group and any fallback use no more
words than an arbitrary legal ordered placement of these fields. -/
theorem Realizes.finish_le (h : b.Realizes d) (room : d.Fits n) :
    b.finish.shape.span ≤ n := by
  have bound := room.2
  rw [h.1] at bound
  obtain ⟨_, ready, hi⟩ := h.2 _ bound
  exact Nat.le_trans ready.finish (by unfold slots; omega)

end Builder
end Omegyu.Std.Packing.Generic
