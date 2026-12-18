import Omegyu.Std.Storage.Packing.Total

/-!
# The inline part of a storage value

A scalar contributes its bits. A side head contributes no bits.
Products, choices and fixed repetitions keep their structure.
The resulting value can use the ordinary shared-field operations.
-/

namespace Omegyu.Std.Packing.Inline

mutual
def ofType : Ty → Ty
  | .tuple ts ns => .tuple (ofFields ts) ns
  | .sum ts ns l =>
    if ts ≠ [] ∧ tagWidth ts.length < 257 then .sum (ofFields ts) ns l else .unit
  | .vector t n pos => if n ≤ 2 ^ 256 then .vector (ofType t) n pos else .unit
  | .array _ | .bytes | .string | .wide _ => .unit
  | t => t

def ofFields : List Ty → List Ty
  | [] => []
  | t :: ts => ofType t :: ofFields ts
end

variable {a b : Ty} {as bs : List Ty} {f : Format a} {g : Format b}
  {fs : Fields as} {gs : Fields bs}

/-- The second format has no side data and can reproduce every
write of the first, including its alignment and surrounding bits. -/
structure Models (f : Format a) (g : Format b) : Prop where
  empty : Image.empty g.side = true
  stop : g.stop = f.stop
  writes : ∀ p x, ∃ y, g.put p y = f.put p x

inductive Related : {as bs : List Ty} → Fields as → Fields bs → Prop where
  | nil : Related .nil .nil
  | cons {a b : Ty} {f : Format a} {g : Format b} {as bs : List Ty} {fs : Fields as} {gs : Fields bs}
      (head : Models f g) (tail : Related fs gs) : Related (.cons f fs) (.cons g gs)

namespace Related

theorem length (r : Related fs gs) : bs.length = as.length := by
  induction r with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem empty (r : Related fs gs) : Image.empty (.tuple gs.sides) = true := by
  induction r with
  | nil => rfl
  | cons h _ ih => exact Bool.and_eq_true_iff.mpr ⟨h.empty, ih⟩

theorem stop (r : Related fs gs) : gs.stop = fs.stop := by
  induction r with
  | nil => rfl
  | cons h _ ih => funext p; rw [Fields.stop, Fields.stop, h.stop, ih]

theorem put (r : Related fs gs) (p : Nat) (xs : Values as) :
    ∃ ys, gs.put p ys = fs.put p xs := by
  induction r generalizing p with
  | nil => exact ⟨(), rfl⟩
  | @cons a b f g as bs fs gs h _ ih =>
    obtain ⟨y, head⟩ := h.writes p xs.1
    obtain ⟨ys, tail⟩ := ih (f.stop p) xs.2
    refine ⟨(y, ys), ?_⟩
    funext w
    rw [Fields.put, Fields.put, h.stop, tail, head]

theorem tuple (r : Related fs gs) (ns : List String) : Models (fs.tuple ns) (gs.tuple ns) :=
  ⟨r.empty, r.stop, r.put⟩

theorem largest (r : Related fs gs) : gs.largest = fs.largest := by
  induction r with
  | nil => rfl
  | cons h _ ih => funext p; rw [Fields.largest, Fields.largest, h.stop, ih]

theorem insert (r : Related fs gs) (p : Nat) (x : Choice as) :
    ∃ y : Choice bs, Choice.index bs y = Choice.index as x ∧
      gs.insert p (Choice.index bs y) (Choice.spread bs y) =
      fs.insert p (Choice.index as x) (Choice.spread as x) := by
  induction r with
  | nil => exact ⟨(), rfl, rfl⟩
  | cons h r ih =>
    cases r with
    | nil =>
      obtain ⟨y, put⟩ := h.writes p x
      exact ⟨y, rfl, put⟩
    | cons =>
      cases x with
      | inl v =>
        obtain ⟨y, put⟩ := h.writes p v
        exact ⟨.inl y, rfl, put⟩
      | inr v =>
        obtain ⟨y, index, put⟩ := ih v
        exact ⟨.inr y, congrArg Nat.succ index, put⟩

theorem choice (r : Related fs gs) (ns : List String) (l : String) (n : Fin 257)
    (outside : as ≠ []) (inside : bs ≠ [])
    (room : as.length ≤ 2 ^ n.val) (space : bs.length ≤ 2 ^ n.val) :
    Models (fs.choice ns l n outside room) (gs.choice ns l n inside space) where
  empty := r.empty
  stop := congrArg (fun m p => m (Range.stop p n)) r.largest
  writes p x := by
    obtain ⟨y, idx, put⟩ := r.insert (Range.stop p n) x
    refine ⟨y, ?_⟩
    funext w
    rw [idx] at put
    simp only [Fields.choice, put, idx]

theorem repeated (h : Models f g) (n : Nat) :
    Related (Vector.fields f n) (Vector.fields g n) := by
  induction n with
  | zero => exact .nil
  | succ _ ih => exact .cons h ih

end Related

private theorem vector_values {t : Ty} (n : Nat) (v : Values (List.replicate n t)) :
    Vector.values (τ := t) n (Values.ofReplicate n v) (Values.length_ofReplicate n v) = v := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih v.2)

theorem Models.vector (h : Models f g) (n : Nat) (pos : 0 < n) (small : n ≤ 2 ^ 256) :
    Models (f.vector n pos small) (g.vector n pos small) where
  empty := (Related.repeated h n).empty
  stop := (Related.repeated h n).stop
  writes p x := by
    obtain ⟨y, put⟩ := (Related.repeated h n).put p (Vector.values n x.1 x.2)
    refine ⟨⟨Values.ofReplicate n y, Values.length_ofReplicate n y⟩, ?_⟩
    simp only [Format.vector, vector_values, put]

theorem Related.sum (r : Related fs gs) (ns : List String) (l : String)
    (ne : as ≠ []) (small : tagWidth as.length < 257) :
    Models (fs.sum ns l) (gs.sum ns l) := by
  have other : bs ≠ [] := by
    intro e
    exact ne (List.length_eq_zero_iff.mp (r.length.symm.trans (by rw [e]; rfl)))
  have eq := congrArg tagWidth r.length
  have fits : tagWidth bs.length < 257 := by rwa [eq]
  rw [Fields.sum, dite_eq_left ne, dite_eq_left small, Fields.sum, dite_eq_left other,
    dite_eq_left fits]
  have tag : (⟨tagWidth bs.length, fits⟩ : Fin 257) = ⟨tagWidth as.length, small⟩ := Fin.ext eq
  have align (n m : Fin 257) (same : m = n) (a b) :
      Models (fs.choice ns l n ne a) (gs.choice ns l m other b) := by
    subst m
    exact r.choice ns l n ne other a b
  exact align _ _ tag _ _

private theorem direct (t : Ty) : Models (.direct t) (layout .unit) :=
  ⟨rfl, rfl, fun _ _ => ⟨(), rfl⟩⟩

mutual
theorem models : (t : Ty) → Models (layout t) (layout (ofType t))
  | .tuple ts ns => (related ts).tuple ns
  | .sum ts ns l => by
    rw [ofType]
    by_cases h : ts ≠ [] ∧ tagWidth ts.length < 257
    · rw [ite_eq_left h]
      exact (related ts).sum ns l h.1 h.2
    · rw [ite_eq_right h, layout, layout, Fields.sum]
      split
      · next ne =>
        rw [dite_eq_right (fun size => h ⟨ne, size⟩)]
        exact direct _
      · exact direct _
  | .vector t n pos => by
    rw [ofType]
    by_cases h : n ≤ 2 ^ 256
    · rw [ite_eq_left h, layout, dite_eq_left h, layout, dite_eq_left h]
      exact (models t).vector n pos h
    · rw [ite_eq_right h, layout, layout, dite_eq_right h]
      exact direct _
  | .array _ | .bytes | .string | .wide _ => direct _
  | .uint _ | .int _ | .bool | .address | .fixed _ =>
    ⟨rfl, rfl, fun _ x => ⟨x, rfl⟩⟩

theorem related : (ts : List Ty) → Related (layouts ts) (layouts (ofFields ts))
  | [] => .nil
  | t :: ts => .cons (models t) (related ts)
end

variable {V : Ty → Type} {c : Context} {t : Ty}

/-- Pass only the inline leaves through a movable field. -/
def take (t : Ty) (x : t.denote) : (ofType t).denote :=
  let g := layout (ofType t)
  g.read 0 ((layout t).put 0 x (fun _ => 0)) g.side.zero

def join (t : Ty) (y : (ofType t).denote) (side : (layout t).side.denote) : t.denote :=
  (layout t).read 0 ((layout (ofType t)).put 0 y (fun _ => 0)) side

def project (e : Expr V t) : Expr V (ofType t) :=
  let g := layout (ofType t)
  g.extract 0 ((layout t).replace 0 e (fun _ => .const 0)) (.const g.side.zero)

def assemble (y : Expr V (ofType t)) (side : Expr V (layout t).side) : Expr V t :=
  (layout t).extract 0 ((layout (ofType t)).replace 0 y (fun _ => .const 0)) side

/-- Replacing the inline leaves and saving the remaining data is
lossless, even for choices with overlapping alternatives. -/
theorem join_take (t : Ty) (x : t.denote) :
    join t (take t x) ((layout t).save x) = x := by
  obtain ⟨y, eq⟩ := (models t).writes 0 x
  let g := layout (ofType t)
  have recover : take t x = y := by
    unfold take
    rw [← eq]
    exact ((congrArg (g.read 0 (g.put 0 y (fun _ => 0)))
      ((Image.empty_unique _ (models t).empty).2 (g.save y)).symm).trans
      (g.read_put _ y (layout_total _ y) _))
  rw [recover, join, eq]
  exact (layout t).read_put _ x (layout_total _ x) _

private theorem zero (c : Context) : Represents c (fun _ => .const 0) (fun _ => 0) :=
  fun _ => rfl

theorem project_eval {e : Expr Ty.denote t} {x : t.denote} (h : e.eval c = .ok x) :
    (project e).eval c = .ok (take t x) :=
  (layout (ofType t)).extract_eval rfl
    ((layout t).replace_eval (layout_total t x) h (zero c) 0) 0

theorem assemble_eval {y : Expr Ty.denote (ofType t)} {side : Expr Ty.denote (layout t).side}
    {v : (ofType t).denote} {s : (layout t).side.denote}
    (hy : y.eval c = .ok v) (hs : side.eval c = .ok s) :
    (assemble (t := t) y side).eval c = .ok (join t v s) :=
  (layout t).extract_eval hs
    ((layout (ofType t)).replace_eval (layout_total _ v) hy (zero c) 0) 0

end Omegyu.Std.Packing.Inline
