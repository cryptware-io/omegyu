import Omegyu.Dsl.Box.Layer

/-!
# Structural folds and packed arenas

The one-step decoder must invert a constructor applied to any block
of children, including when more nodes have been appended. Induction
then gives a round trip for the entire value. No branching factor or
particular leaf type appears in the proof.
-/

namespace Omegyu.Box

variable {X Y Z N : Type}

theorem Layer.map_id (l : Layer N X) : l.map id = l := by
  simp [Layer.map]

theorem Layer.map_comp (l : Layer N X) (f : X → Y) (g : Y → Z) :
    (l.map f).map g = l.map (g ∘ f) := by simp [Layer.map]

theorem Layer.map_ap (l : Layer (Y → Z) X) (r : Layer Y X) {W : Type} (f : X → W) :
    (l.ap r).map f = (l.map f).ap (r.map f) := by simp [Layer.map, Layer.ap]

theorem Coalgebra.fold_eq (c : Coalgebra X N) (a : Algebra N Y) (x : X) :
    c.fold a x = a ((c.project x).map (c.fold a)) := by
  rw [fold]
  have h (xs : List X) : xs.attach.map (fun y => c.fold a y.val) = xs.map (c.fold a) := by
    change xs.attach.map (c.fold a ∘ Subtype.val) = _
    rw [← List.map_map (g := c.fold a) (f := Subtype.val), List.attach_map_subtype_val]
  rw [h]
  rfl

theorem Coalgebra.fusion (c : Coalgebra X N) (a : Algebra N Y) (b : Algebra N Z) (f : Y → Z)
    (commutes : ∀ l, f (a l) = b (l.map f)) (x : X) : f (c.fold a x) = c.fold b x := by
  induction x using Coalgebra.fold.induct c with
  | case1 x ih =>
    rw [fold_eq, fold_eq c b, commutes, Layer.map_comp]
    congr 1
    unfold Layer.map
    congr 1
    exact List.map_congr_left fun y h => ih ⟨y, h⟩

/-- A stored interval recovers exactly the designated children, even if
other siblings have been emitted since the node was prepared. -/
theorem readMany_block (before : Array X) (xs : List X) (after : Array X)
    (bound : before.size + xs.length < 2 ^ 256) :
    readMany (before ++ xs.toArray ++ after) ((Layer.many xs).label before.size) = some xs := by
  have small : before.size < 2 ^ 256 := by omega
  simp only [readMany, Layer.many, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
    Nat.mod_eq_of_lt small, Array.size_append, List.size_toArray]
  rw [ite_eq_left (by omega), Array.append_assoc, Array.extract_append_right]
  simp [Array.extract_append]

/-- A local property of the label with its immediate children in place.
The suffix accounts for roots that have already been emitted beside it. -/
def Layer.Post (l : Layer N X) (pred : Array X → N → Prop) : Prop :=
  ∀ before after : Array X, before.size + l.children.length < 2 ^ 256 →
    pred (before ++ l.children.toArray ++ after) (l.label before.size)

namespace Layer

theorem post_pure {p : Array X → N → Prop} {v : N}
    (h : ∀ ns, p ns v) : (pure (X := X) v).Post p :=
  fun _ _ _ => h _

theorem post_ap {l : Layer (Y → Z) X} {r : Layer Y X}
    {p : Array X → Y → Prop} {q : Array X → Z → Prop}
    (field : r.Post p) (prev : l.Post (fun ns f => ∀ v, p ns v → q ns (f v))) :
    (l.ap r).Post q := by
  intro before after bound
  simp only [ap, List.length_append] at bound
  have h := prev before (r.children.toArray ++ after) (by omega)
  have hv := field (before ++ l.children.toArray) after (by
    simp only [Array.size_append, List.size_toArray]; omega)
  simp only [Array.append_assoc, Array.size_append, List.size_toArray] at h hv
  have append : (l.children ++ r.children).toArray = l.children.toArray ++ r.children.toArray := by
    apply Array.toList_inj.mp
    simp
  simp only [ap, append, Array.append_assoc]
  exact h _ hv

theorem post_value {l : Layer (Y → Z) X} {v : Y} {q : Array X → Z → Prop}
    (prev : l.Post (fun ns f => q ns (f v))) : (l.ap (pure v)).Post q := by
  intro before after bound
  simpa only [ap, pure, List.append_nil] using prev before after (by simpa [ap, pure] using bound)

end Layer

abbrev Reader (X N : Type) := Array X → N → Option X

/-- The entire obligation on a user-supplied layer and its decoder. -/
def Coalgebra.Inverts (c : Coalgebra X N) (read : Reader X N) : Prop :=
  ∀ x, (c.project x).Post (fun vs n => read vs n = some x)

namespace Plan

variable {read : Reader X N}

private def run (read : Reader X N) (vs : Array X) (ns : Array N) : Option (Array X) :=
  ns.toList.foldlM (fun xs n => do return xs.push (← read xs n)) vs

private theorem run_push (vs : Array X) (ns : Array N) (n : N) (out : Array X)
    (ok : run read vs ns = some out) {v : X} (last : read out n = some v) :
    run read vs (ns.push n) = some (out.push v) := by
  unfold run at *
  rw [Array.toList_push, List.foldlM_append, ok]
  simp [last]

private def Good (read : Reader X N) (v : X) (b : Plan N) : Prop :=
  ∀ ns, ns.size ≤ (b ns).1.size ∧
    ∀ vs, vs.size = ns.size → run read #[] ns = some vs → (b ns).1.size < 2 ^ 256 →
      ∃ extra, (vs ++ extra).size = (b ns).1.size ∧
        run read #[] (b ns).1 = some (vs ++ extra) ∧
        ∀ tail, read (vs ++ extra ++ tail) (b ns).2 = some v

private def Pending (read : Reader X N) (vs : Array X) (roots : Array N) (xs : Array X) : Prop :=
  xs.size = roots.size ∧ ∀ tail, run read (vs ++ tail) roots = some (vs ++ tail ++ xs)

private theorem Pending.push {vs xs : Array X} {roots : Array N}
    (old : Pending read vs roots xs) {n : N} {v : X} (extra : Array X)
    (last : ∀ tail, read (vs ++ extra ++ tail) n = some v) :
    Pending read (vs ++ extra) (roots.push n) (xs.push v) := by
  refine ⟨by simp [old.1], fun tail => ?_⟩
  rw [Array.append_assoc, Array.append_push]
  apply run_push _ _ _ _ (old.2 _)
  simpa only [Array.append_assoc] using last (tail ++ xs)


private theorem gather_good (xs : List X) (f : X → Plan N)
    (ih : ∀ x ∈ xs, Good read x (f x)) (ns roots : Array N) :
    let out := gather (xs.map f) ns roots
    ns.size ≤ out.1.size ∧
    ∀ vs values, vs.size = ns.size → run read #[] ns = some vs →
      Pending read vs roots values → out.1.size + out.2.size < 2 ^ 256 →
      ∃ more, (vs ++ more).size = out.1.size ∧ run read #[] out.1 = some (vs ++ more) ∧
        Pending read (vs ++ more) out.2 (values ++ xs.toArray) := by
  induction xs generalizing ns roots with
  | nil =>
    refine ⟨Nat.le_refl _, fun vs _ eq ok old _ => ⟨#[], ?_, ?_, ?_⟩⟩
    · simpa [gather] using eq
    · simpa [gather] using ok
    · simpa [gather] using old
  | cons x xs rec =>
    simp only [List.map_cons, gather]
    have head := ih x (by simp) ns
    have tail := rec (fun y h => ih y (by simp [h])) (f x ns).1 (roots.push (f x ns).2)
    refine ⟨Nat.le_trans head.1 tail.1, ?_⟩
    intro vs values eq ok old bound
    have := tail.1
    obtain ⟨extra, eq', ok', last⟩ := head.2 vs eq ok (by omega)
    obtain ⟨more, size, done, ready⟩ :=
      tail.2 _ _ eq' ok' (old.push extra last) bound
    refine ⟨extra ++ more, ?_, ?_, ?_⟩
    · rw [← Array.append_assoc, size]
    · rw [← Array.append_assoc, done]
    · rw [← Array.append_assoc]
      have h : values ++ (x :: xs).toArray = values.push x ++ xs.toArray := by
        apply Array.toList_inj.mp
        simp
      rw [h]
      exact ready

private theorem fold_good {c : Coalgebra X N} (inv : c.Inverts read) (x : X) :
    Good read x (c.fold algebra x) := by
  induction x using Coalgebra.fold.induct c with
  | case1 x ih =>
    rw [Coalgebra.fold_eq]
    intro ns
    let l := c.project x
    let out := gather (l.children.map (c.fold algebra)) ns #[]
    have done := gather_good l.children (c.fold algebra) (read := read)
      (fun y h => ih ⟨y,h⟩) ns #[]
    change ns.size ≤ (out.1 ++ out.2).size ∧ _
    refine ⟨Nat.le_trans done.1 (by rw [Array.size_append]; exact Nat.le_add_right _ _), ?_⟩
    intro vs eq ok small
    change (out.1 ++ out.2).size < 2 ^ 256 at small
    rw [Array.size_append] at small
    obtain ⟨more, size, body, roots⟩ := done.2 vs #[] eq ok ⟨rfl, fun _ => rfl⟩ small
    change (vs ++ more).size = out.1.size at size
    change run read #[] out.1 = some (vs ++ more) at body
    simp only [Array.empty_append] at roots
    have lengths : l.children.length = out.2.size := by
      simpa using roots.1
    refine ⟨more ++ l.children.toArray, ?_, ?_, ?_⟩
    · change (vs ++ _).size = (out.1 ++ out.2).size
      rw [← Array.append_assoc, Array.size_append, size, Array.size_append]
      congr 1
    · change run read #[] (out.1 ++ out.2) = _
      have next := roots.2 #[]
      rw [Array.append_empty] at next
      rw [← Array.append_assoc]
      unfold run at *
      rw [Array.toList_append, List.foldlM_append, body]
      exact next
    · intro tail
      change read _ (l.label out.1.size) = _
      rw [← Array.append_assoc, ← size]
      apply inv x (vs ++ more) tail
      change (vs ++ more).size + l.children.length < _
      rw [size, lengths]
      exact small

end Plan

/-- A local inverse for each constructor suffices for a global inverse,
for any nesting depth and every representable tree size. -/
theorem Coalgebra.decode_emit (c : Coalgebra X N) {read : Reader X N}
    (inv : c.Inverts read) (x : X) (bound : (c.emit x #[]).size ≤ 2 ^ 256) :
    decode? read (c.emit x #[]).toList = some x := by
  let b := c.fold Plan.algebra x
  have small : (b #[]).1.size < 2 ^ 256 := by
    rw [emit, Plan.finish, Array.size_push] at bound
    exact bound
  obtain ⟨extra, _, body, last⟩ := (Plan.fold_good inv x #[]).2 #[] rfl rfl small
  have final := last #[]
  rw [Array.append_empty] at final
  have out := Plan.run_push _ _ _ _ body final
  change (Plan.run read #[] (Plan.finish b #[])).bind Array.back? = _
  erw [out]
  simp

end Omegyu.Box
