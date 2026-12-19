import Omegyu.Std.Storage.Packing.Generic.Projection.Law
import Omegyu.Std.Storage.Packing.Indexed.Law

/-!
# Whole replacement across shared and independent storage

A read combines the two projections. A write replaces the public
value and preserves both the other bits and every outside subtree.
-/

namespace Omegyu.Std.Packing.Mixed

variable {ι : Operand} {t : Ty} {c : Context} {p : Mixed Ty.denote t}
  {loc : Place (.value p.bits.block)} {head : Place (sideSchema t).access.storage}
  {read : p.bits.block.denote → (Inline.ofType t).denote} {put frame}

def observe (p : Mixed Ty.denote t) (read : p.bits.block.denote → (Inline.ofType t).denote)
    (loc : Place (.value p.bits.block)) (head : Place (sideSchema t).access.storage)
    (s : State) : t.denote :=
  Inline.join t (read (s.get loc)) ((sideSchema t).access.decode (s.view head))

theorem load_run (model : p.bits.Models c read put frame)
    (place : p.bits.ref.eval c = .ok loc) (side : p.side.eval c = .ok head)
    (s : State) {ρ : Ty} (k : Expr Ty.denote t → Stmt Ty.denote ι ρ) :
    (p.load ρ k).run c s = (k (.var (p.observe read loc head s))).run c s := by
  simp only [load, Cell.load, Code.bind_apply]
  rw [model.load_run place, (sideSchema t).correct.read side]
  have assemble (x : (Inline.ofType t).denote) (y : (layout t).side.denote) :=
    Inline.assemble_eval (c := c) (t := t) (y := .var x) (side := .var y) rfl rfl
  simp only [val, Code.stmt, Stmt.run, assemble, Except.pure_eq, Except.ok_bind, observe]

/-- The focus law specifies exactly what is preserved at the shared
block. Every disjoint subtree keeps its entire view. -/
theorem set_run (model : p.bits.Models c read put frame)
    (place : p.bits.ref.eval c = .ok loc) (side : p.side.eval c = .ok head)
    (apart : ¬loc.Within head) {x : t.denote} {e : Expr Ty.denote t}
    (value : e.eval c = .ok x)
    (sized : (sideSchema t).access.Sized ((layout t).save x)) (s : State) :
    ∃ u, (∀ (ρ : Ty) (k : Unit → Stmt Ty.denote ι ρ),
      (p.set e ρ k).run c s = (k ()).run c u) ∧
      p.observe read loc head u = x ∧ frame (s.get loc) (u.get loc) ∧
      (∀ {σ} (q : Place σ), State.Separate loc q → State.Separate head q → u.view q = s.view q) ∧
      (∀ {σ} (q : Place σ), loc.Within q → head.Within q → State.Kept q s u) := by
  let y := Inline.take t x
  let v := s.set loc (put (s.get loc) y)
  have projected := Inline.project_eval (t := t) (c := c) (e := .var x) rfl
  have saved := (layout t).keep_eval (c := c) (e := .var x) (layout_total t x) rfl
  obtain ⟨u, write, decoded, keep⟩ := (sideSchema t).correct.write side saved sized
    (Change.ofType_total t _) v ι
  have first : State.Kept loc s v := State.kept_write loc s (List.prefix_refl _) _ _
  have updated : u.get loc = put (s.get loc) y :=
    (keep.places loc apart).trans (State.read_write_same _ _ _ _ _ _
      (Ty.fits_of_static _ _ model.fixed))
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ k
    simp only [set, Cell.set, Code.bind_apply, val, Code.stmt, Stmt.run, value,
      Except.pure_eq, Except.ok_bind]
    rw [model.set_run place projected]
    exact write ρ k
  · rw [observe, updated, model.same, decoded]
    exact Inline.join_take t x
  · rw [updated]
    exact model.other _ _
  · exact fun q l r => (keep.view q r).trans (first.view q l)
  · exact fun _ l r => (first.lift l).trans (keep.lift r)

end Omegyu.Std.Packing.Mixed

namespace Omegyu.Std.Packing.Inline

mutual
theorem first_width : (t : Ty) → firstWidth (ofType t) = firstWidth t
  | .tuple ts ns => first_fields ts
  | .sum ts ns l => by
    rw [ofType]
    by_cases h : ts ≠ [] ∧ tagWidth ts.length < 257
    · rw [ite_eq_left h, firstWidth, firstWidth, (related ts).length, first_fields]
    · rw [ite_eq_right h]
      by_cases nonempty : ts = []
      · subst ts; rfl
      · have bound : ¬tagWidth ts.length < 257 := fun lt => h ⟨nonempty, lt⟩
        have len : ¬ts.length ≤ 1 := fun le => bound (by simp [tagWidth, le])
        change 0 = _
        rw [firstWidth, ite_eq_right len, dite_eq_right bound]
  | .vector t n pos => by
    rw [ofType]
    by_cases h : n ≤ 2 ^ 256
    · rw [ite_eq_left h, firstWidth, firstWidth, ite_eq_left h, ite_eq_left h, first_width]
    · rw [ite_eq_right h]
      change 0 = _
      rw [firstWidth, ite_eq_right h]
  | .uint _ | .int _ | .fixed _ | .address | .bool | .array _ | .bytes | .string | .wide _ => rfl

theorem first_fields : (ts : List Ty) → firstOf (ofFields ts) = firstOf ts
  | [] => rfl
  | t :: ts => by rw [ofFields, firstOf, firstOf, first_width, first_fields]
end

/-- Removing the side heads preserves the entire placement problem,
including the first scalar's alignment and any permitted padding. -/
theorem space (t : Ty) : Reservation.Space.value (ofType t) = Reservation.Space.value t := by
  have fits : (Request.ofType (ofType t)).Fits = (Request.ofType t).Fits := by
    funext p e
    exact propext (by rw [layout_tight, layout_tight, (models t).stop])
  unfold Reservation.Space.value
  dsimp only
  congr 1
  · exact first_width t
  · exact (models t).stop

end Omegyu.Std.Packing.Inline

namespace Omegyu.Std.Packing.Mixed

open Generic Omegyu.Std.Packing.Reservation

/-- A mixed field contributes the public type's ordered inline request
and exactly its own side heads. The same condition applies with pins. -/
theorem room {α : Type} (t : Ty) (decode : t.denote → α)
    (rs : List Interval) (p e : Nat) :
    Plan.Room rs (components t decode) p e ↔
      let side := Space.independent (layout t).side.size
      let bits := Space.value t
      if first t = some true then
        ∃ mid, Plan.Fits rs side p mid ∧ Plan.Fits rs bits mid e
      else ∃ mid, Plan.Fits rs bits p mid ∧ Plan.Fits rs side mid e := by
  simp only [components]
  split <;> simp only [Plan.Room, Binding.leaf, (Inline.models t).empty, ↓reduceIte,
    Inline.space, sideSchema, Change.use_size]

end Omegyu.Std.Packing.Mixed

namespace Omegyu.Std.Packing

variable {α : Type} {t : Ty}

/-- The public field reads through its decoder and a sized assignment
replaces that observation. The caller specifies what to keep. -/
def Mixed.law (t : Ty) (decode : t.denote → α) : Binding.Law α (fun V => Mixed V t) :=
  fun c h get keep => ∀ (ι : Operand) s,
    (∃ x, decode x = get s ∧ ∀ ρ (k : Expr Ty.denote t → Stmt Ty.denote ι ρ),
      (h.load ρ k).run c s = (k (.var x)).run c s) ∧
    ∀ (e : Expr Ty.denote t) (x : t.denote), e.eval c = .ok x →
      (sideSchema t).access.Sized ((layout t).save x) →
      ∃ u, (∀ ρ (k : Unit → Stmt Ty.denote ι ρ), (h.set e ρ k).run c s = (k ()).run c u) ∧
        get u = decode x ∧ keep s u

namespace Generic

/-- Compose the columns of a copied field under any enclosing record.
The inline focus can cover a whole block or any of its checked parts. -/
theorem Implements.mixed {σ : Shape} {block : Ty}
    (lens : Focus.Lens block (Inline.ofType t)) (decode : t.denote → α)
    (bits : Location σ (.value block)) (side : Location σ (sideSchema t).access.storage)
    (apart : ∀ p, ¬(bits.place p).Within (side.place p)) :
    Implements (σ := σ) (S := fun V => Mixed V t)
      (fun w => decode (Inline.join t (lens.read (bits.read w))
        ((sideSchema t).access.decode (side.read w))))
      (fun r => ⟨lens.bind (bits.ref r), side.ref r⟩)
      (Mixed.law t decode) (fun p s u => State.Kept p s u ∧
        lens.frame (s.get (bits.place p)) (u.get (bits.place p)) ∧
        ∀ {τ} (q : Place τ), State.Separate (bits.place p) q →
          State.Separate (side.place p) q → u.view q = s.view q) := by
  intro c r p resolved R weaken ι s
  let h : Mixed Ty.denote t := ⟨lens.bind (bits.ref r), side.ref r⟩
  have focus : h.bits.Models c lens.read lens.put lens.frame := lens.valid _
  have loc : h.bits.ref.eval c = .ok (bits.place p) := bits.eval resolved
  have head : h.side.eval c = .ok (side.place p) := side.eval resolved
  constructor
  · exact ⟨h.observe lens.read (bits.place p) (side.place p) s,
      by simp only [bits.view, side.view]; rfl,
      fun _ k => Mixed.load_run focus loc head s k⟩
  · intro e x value sized
    obtain ⟨u, run, same, rest, outside, kept⟩ :=
      Mixed.set_run focus loc head (apart p) value sized s
    refine ⟨u, run, ?_, weaken s u ⟨kept p (bits.within p) (side.within p), rest, outside⟩⟩
    simp only [bits.view, side.view]
    exact congrArg decode same

end Generic
end Omegyu.Std.Packing
