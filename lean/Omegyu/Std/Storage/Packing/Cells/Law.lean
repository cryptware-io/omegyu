import Omegyu.Std.Storage.Packing.Indexed.Law

/-!
# Mutable collections of complete storage subtrees

Each child owns its storage, including nested counts and data words.
A write to one item leaves all other elements and their contents intact.
A pop clears the removed item's heads. Shrinking alone retains the item.
-/

namespace Omegyu.Std.Packing

variable {ι : Operand} {t ρ : Ty} {c : Context} {s : State}

mutual
private theorem zero_fits : (t : Ty) → t.Fits t.zero
  | .bytes | .string | .array _ => by simp [Ty.Fits, Ty.zero]
  | .tuple ts _ => zeros_fit ts
  | .sum ts _ _ => by
    have clear : Choice.spread ts (Choice.zero ts) = Values.zero ts := by
      match ts with
      | [] | [_] | _ :: _ :: _ => rfl
    simp only [Ty.Fits, Ty.zero, clear]
    exact zeros_fit ts
  | .vector a _ _ => by
    intro x mem
    obtain rfl := (List.mem_replicate.mp mem).2
    exact zero_fits a
  | .uint _ | .int _ | .fixed _ | .wide _ | .bool | .address => trivial

private theorem zeros_fit : (ts : List Ty) → Values.Fits ts (Values.zero ts)
  | [] => trivial
  | t :: ts => ⟨zero_fits t, zeros_fit ts⟩
end

private theorem clear_count {σ : Shape} {xs : Ref Ty.denote (.list σ)}
    {p : Place (.list σ)} (base : xs.eval c = .ok p) (k : Unit → Stmt Ty.denote ι ρ) :
    ∃ u, (xs.count.set (.const 0) ρ k).run c s = (k ()).run c u ∧
      u.view p = [] ∧ State.Kept p s u := by
  refine ⟨s.set p.count 0, ?_, ?_, State.kept_write p s (List.prefix_refl _) _ _⟩
  · obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
    simp [evm_simp, resolved, Place.count]
  · have same : (s.set p.count 0).get p.count = 0 := State.read_write_same _ _ _ _ _ _ trivial
    rw [State.view, same]
    rfl

theorem Schema.clear_run (f : Schema t) {xs : Ref Ty.denote f.access.storage}
    {p : Place f.access.storage} (base : xs.eval c = .ok p) (k : Unit → Stmt Ty.denote ι ρ) :
    ∃ u, (f.clear xs ρ k).run c s = (k ()).run c u ∧
      u.view p = f.access.storage.blank ∧ State.Kept p s u := by
  induction f generalizing s k with
  | raw t =>
    refine ⟨s.set p t.zero, ?_, State.view_set_same _ _ (zero_fits t),
      State.kept_write p s (List.prefix_refl _) _ _⟩
    obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
    simp only [clear, evm_simp]
    erw [resolved]
    rfl
  | pack _ _ ih => exact ih base k
  | pair src whole l r left right =>
    have loc : xs.fst.eval c = .ok p.fst ∧ xs.snd.eval c = .ok p.snd := by
      obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
      simp [Ref.eval, evm_simp, Place.fst, Place.snd]
      erw [resolved]
    obtain ⟨u, one, lhs, a⟩ := left (s := s) loc.1 (fun _ => r.clear xs.snd ρ k)
    obtain ⟨v, two, rhs, b⟩ := right (s := u) loc.2 k
    refine ⟨v, one.trans two, ?_, (a.lift p.within_fst).trans (b.lift p.within_snd)⟩
    exact Prod.ext ((b.view p.fst (fun a b => Place.not_within_fst_snd a b)).trans lhs) rhs
  | array _ _ => exact clear_count base k
  | packed _ => exact clear_count base k

namespace Cells

variable (f : Schema t) (p : Place (.list f.access.storage)) (s : State)

def contents : List t.denote := (s.view p).map f.access.decode

theorem list_view {α : Type} (decode : t.denote → α) :
    letI := (Entries.cells f decode).list
    s.as (List α) p = (contents f p s).map decode := by
  change (s.view p).map (decode ∘ f.access.decode) = _
  rw [contents, List.map_map]

theorem array_view {α : Type} (decode : t.denote → α) :
    letI := (Entries.cells f decode).array
    s.as (Array α) p = ((contents f p s).map decode).toArray :=
  congrArg List.toArray (list_view f p s decode)

theorem length_contents : (contents f p s).length = (s.get p.count).toNat := by
  simp [contents, State.view]

variable {f p s} {a : Cells Ty.denote f}
    {i : Expr Ty.denote .u256} {j : U256} {e : Expr Ty.denote t} {x : t.denote}

theorem length_run (base : a.base.eval c = .ok p) (k : Expr Ty.denote .u256 → Stmt Ty.denote ι ρ) :
    (a.length ρ k).run c s = (k (.var (BitVec.ofNat 256 (contents f p s).length))).run c s := by
  rw [length_contents]
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
  simp only [length, Ref.length, evm_simp, resolved, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem at_run (base : a.base.eval c = .ok p) (idx : i.eval c = .ok j)
    (below : j.toNat < (contents f p s).length) (k : Cell Ty.denote f → Stmt Ty.denote ι ρ) :
    (a.at i ρ k).run c s = (k (a.item (.var j))).run c s := by
  rw [length_contents] at below
  exact Std.List.at_run base idx (BitVec.lt_def.mpr below) k

theorem grow_run (base : a.base.eval c = .ok p)
    (room : (contents f p s).length + 1 < 2 ^ 256) (k : Cell Ty.denote f → Stmt Ty.denote ι ρ) :
    (a.grow ρ k).run c s =
      (k (a.item (.var (s.get p.count)))).run c (s.set p.count (s.get p.count + 1)) := by
  rw [length_contents] at room
  exact Std.List.grow_run base room k

theorem shrink_run (base : a.base.eval c = .ok p) (nonempty : s.get p.count ≠ 0)
    (k : Unit → Stmt Ty.denote ι ρ) :
    (a.shrink ρ k).run c s = (k ()).run c (s.set p.count (s.get p.count - 1)) :=
  Std.List.shrink_run base nonempty k

private theorem at_item {n : Nat} (h : n < (contents f p s).length) :
    (contents f p s)[n] = f.access.decode (s.view (p.item (BitVec.ofNat 256 n))) := by
  simp only [contents, State.view, List.getElem_map, List.getElem_range]

private theorem count_eq {u : State} (frame : State.Kept (p.item j) s u) :
    u.get p.count = s.get p.count := by
  apply frame.places
  intro h
  have := List.IsPrefix.length_le h.2.2
  simp [Place.item, Place.count] at this
  omega

private theorem view_count (v i : U256) :
    (s.set p.count v).view (p.item i) = s.view (p.item i) := by
  apply State.view_set_of_not_within
  intro h
  have := List.IsPrefix.length_le h.2.2
  simp [Place.item, Place.count] at this
  omega

theorem getAt_run (base : a.base.eval c = .ok p) (idx : i.eval c = .ok j)
    (below : j.toNat < (contents f p s).length) (k : Expr Ty.denote t → Stmt Ty.denote ι ρ) :
    (a.getAt i ρ k).run c s = (k (.var (contents f p s)[j.toNat])).run c s := by
  rw [getAt, Code.bind_apply, at_run base idx below, at_item below]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact f.correct.read (Indexed.item_eval base (i := .var j) rfl) s k

private theorem index_ne {i : Nat} (small : i < 2 ^ 256) (ne : i ≠ j.toNat) :
    BitVec.ofNat 256 i ≠ j := by
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
  exact ne h

theorem setAt_run (base : a.base.eval c = .ok p) (idx : i.eval c = .ok j)
    (arg : e.eval c = .ok x) (fits : f.access.Fits x) (size : f.access.Sized x)
    (below : j.toNat < (contents f p s).length) (k : Unit → Stmt Ty.denote ι ρ) :
    ∃ s', (a.setAt i e ρ k).run c s = (k ()).run c s' ∧
      contents f p s' = (contents f p s).set j.toNat x ∧ State.Kept p s s' := by
  obtain ⟨u, run, read, frame⟩ := f.correct.write
    (Indexed.item_eval base (i := .var j) rfl) arg size fits s ι
  refine ⟨u, ?_, ?_, frame.lift (p.within_item _)⟩
  · rw [setAt, Code.bind_apply, at_run base idx below]
    exact run ρ k
  · apply List.ext_getElem
    · rw [List.length_set, length_contents, length_contents, count_eq frame]
    · intro i hu hs
      rw [List.length_set] at hs
      rw [at_item hu, List.getElem_set]
      by_cases eq : j.toNat = i
      · subst i
        simp [BitVec.setWidth_eq, read]
      · have lt := hs
        rw [length_contents] at lt
        rw [ite_eq_right eq, at_item hs, frame.view _
          (Indexed.items_apart p (index_ne (Nat.lt_trans lt (s.get p.count).isLt) (Ne.symm eq)))]

theorem push_run (base : a.base.eval c = .ok p) (arg : e.eval c = .ok x)
    (fits : f.access.Fits x) (size : f.access.Sized x)
    (room : (contents f p s).length + 1 < 2 ^ 256) (k : Unit → Stmt Ty.denote ι ρ) :
    ∃ s', (a.push e ρ k).run c s = (k ()).run c s' ∧
      contents f p s' = contents f p s ++ [x] ∧ State.Kept p s s' := by
  let n := s.get p.count
  obtain ⟨u, run, read, frame⟩ := f.correct.write
    (Indexed.item_eval base (i := .var n) rfl) arg size fits (s.set p.count (n + 1)) ι
  refine ⟨u, ?_, ?_, (State.kept_write p s (List.prefix_refl _) .u256 _).trans
    (frame.lift (p.within_item _))⟩
  · rw [push, Code.bind_apply, grow_run base room]
    exact run ρ k
  · have len : (contents f p s).length = n.toNat := length_contents _ _ _
    have count : u.get p.count = n + 1 :=
      (count_eq frame).trans (State.read_write_same _ _ _ _ _ _ trivial)
    apply List.ext_getElem
    · rw [List.length_append, List.length_singleton, length_contents, count, len,
        BitVec.toNat_add, show (1 : U256).toNat = 1 from rfl, Nat.mod_eq_of_lt (len ▸ room)]
    · intro i hu hs
      rw [at_item hu]
      by_cases lt : i < (contents f p s).length
      · rw [List.getElem_append_left lt, at_item lt]
        rw [len] at lt
        rw [frame.view _ (Indexed.items_apart p
          (index_ne (Nat.lt_trans lt n.isLt) (Nat.ne_of_lt lt))), view_count]
      · rw [List.length_append, List.length_singleton] at hs
        rw [List.getElem_append_right (by omega)]
        have last : i = n.toNat := by omega
        subst i
        simp
        exact (congrArg (fun i => f.access.decode (u.view (p.item i))) (BitVec.setWidth_eq n)).trans read

theorem pop_empty (base : a.base.eval c = .ok p) (empty : contents f p s = [])
    (k : Expr Ty.denote t → Stmt Ty.denote ι ρ) :
    (a.pop ρ k).run c s = .error (.panic 0x31) := by
  rw [pop, Code.bind_apply, length_run base, empty]
  rfl

/-- Removing an item returns its previous contents, drops it from the
decoded sequence and clears every head in its former location. -/
theorem pop_run (base : a.base.eval c = .ok p) (nonempty : contents f p s ≠ [])
    (k : Expr Ty.denote t → Stmt Ty.denote ι ρ) :
    ∃ s', (a.pop ρ k).run c s = (k (.var ((contents f p s).getLast nonempty))).run c s' ∧
      contents f p s' = (contents f p s).dropLast ∧
      s'.view (p.item (s.get p.count - 1)) = f.access.storage.blank ∧ State.Kept p s s' := by
  let n := s.get p.count
  let last := n - 1
  have len : (contents f p s).length = n.toNat := length_contents _ _ _
  have positive : 0 < n.toNat := len ▸ List.length_pos_iff.mpr nonempty
  have pred : last.toNat = n.toNat - 1 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr positive)
  let cell := a.item (.var last)
  have loc : (Ref.eval cell c) = .ok (p.item last) :=
    Indexed.item_eval base (i := .var last) rfl
  let x := f.access.decode (s.view (p.item last))
  let next := fun _ : Unit => (a.base.count.set (.var last) ρ fun _ => k (.var x))
  obtain ⟨u, run, cleared, kept⟩ := f.clear_run (s := s) loc next
  refine ⟨u.set p.count last, ?_, ?_, (view_count _ _).trans cleared,
    (kept.lift (p.within_item _)).trans (State.kept_write p u (List.prefix_refl _) _ _)⟩
  · have eq : (contents f p s).getLast nonempty = x := by
      rw [List.getLast_eq_getElem, at_item, len, ← pred]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rfl
    have nz : n ≠ 0#256 := fun hz => by simp [hz] at positive
    have one : (1#256).toNat = 1 := rfl
    rw [eq, pop, Code.bind_apply, length_run base, len]
    simp only [evm_simp, BitVec.ofNat_toNat, BitVec.setWidth_eq, nz, decide_false,
      Bool.not_false, ite_true, one, Nat.succ_le_of_lt positive]
    unfold Cell.load
    erw [f.correct.read loc, run]
    unfold next
    obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
    simp only [evm_simp, resolved]
  · have count : (u.set p.count last).get p.count = last :=
      State.read_write_same _ _ _ _ _ _ trivial
    apply List.ext_getElem
    · rw [List.length_dropLast, len, length_contents, count, pred]
    · intro i before _
      rw [length_contents, count] at before
      rw [List.getElem_dropLast, at_item, at_item, view_count]
      rw [kept.view _ (Indexed.items_apart p (index_ne (Nat.lt_trans before last.isLt)
        (Nat.ne_of_lt before)))]

theorem toArray_run (base : a.base.eval c = .ok p) (k : Expr Ty.denote (.array t) → Stmt Ty.denote ι ρ) :
    (a.toArray ρ k).run c s = (k (.var (contents f p s))).run c s :=
  ((Indexed.whole f.access).array_correct f.correct).read base s k

end Cells
end Omegyu.Std.Packing
