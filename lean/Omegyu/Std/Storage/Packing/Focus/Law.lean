import Omegyu.Std.Storage.Packing.Focus
import Omegyu.Std.Storage.Packing.Binding.Law
import Omegyu.Std.Storage.Packing.Lane.Law

/-!
# Reading and updating nested members

The frame starts with disjoint parts of a block or the other positions
in a word. Each projection adds the untouched sibling to that frame.
A single write preserves all of them, in either storage region.
-/

namespace Omegyu.Focus

open Std.Packing

variable {c : Context} {t : Ty}

private theorem block_static (n : Nat) : (Block.ofSize n).ty.dynamic = false := by
  have h (k : Nat) : Values.dynamic (Block.types k) = false := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => exact h (k + 2)

theorem direct_models (r : Ref Ty.denote (.value t)) (fixed : t.dynamic = false) :
    Models (direct r) c id (fun _ x => x) (fun _ _ => True) where
  fixed := fixed
  get h := h
  set _ h := h
  overwrite := by
    intro make h
    cases h
    exact fun h _ => h
  same _ _ := rfl
  other _ _ := trivial

theorem part_models {g : Group} (q : Part.Total g t) (r : Ref Ty.denote (.value g.block.ty)) :
    Models (part q r) c q.read q.put
      (fun w w' => ∀ {σ} (k : Std.Packing.Part g σ), q.index ≠ k.index → k.read w' = k.read w) where
  fixed := block_static g.count
  get h := q.extract_eval h
  set hw hx := q.replace_eval hw hx (q.total _)
  overwrite := by intro make h; cases h
  same w x := q.read_put w x (q.total x)
  other _ _ _ _ ne := Part.read_other ne _ _

theorem lane_models (l : Lane.Total t) (r : Ref Ty.denote (.value .u256))
    {i : Expr Ty.denote .u256} {j : U256} (idx : i.eval c = .ok j) :
    Models (lane l i r) c (l.read j.toNat) (l.put j.toNat)
      (fun w w' => ∀ k, j.toNat % l.perWord ≠ k % l.perWord → l.read k w' = l.read k w) where
  fixed := rfl
  get h := l.extract_eval idx h
  set hw hx := l.replace_eval idx hw hx (l.total _)
  overwrite := by intro make h; cases h
  same w x := l.read_put _ w x (l.total x)
  other _ _ _ ne := l.read_other ne _ _

/-- A focus that can be installed at any reference to its block.
The lens carries the observation and the frame used in field laws. -/
structure Lens (block t : Ty) where
  extract : Expr Ty.denote block → Expr Ty.denote t
  replace : Expr Ty.denote block → Expr Ty.denote t → Expr Ty.denote block
  overwrite : Option (Expr Ty.denote t → Expr Ty.denote block)
  read : block.denote → t.denote
  put : block.denote → t.denote → block.denote
  frame : block.denote → block.denote → Prop
  valid : ∀ {c} (r : Ref Ty.denote (.value block)),
    (Focus.mk block r extract replace overwrite).Models c read put frame

namespace Lens

variable {block t : Ty}

def bind (l : Lens block t) (r : Ref Ty.denote (.value block)) : Focus Ty.denote t :=
  ⟨_, r, l.extract, l.replace, l.overwrite⟩

def whole (fixed : t.dynamic = false) : Lens t t :=
  ⟨id, fun _ x => x, some id, id, fun _ x => x, fun _ _ => True, fun r => direct_models r fixed⟩

def shared {g : Group} (q : Part.Total g t) : Lens g.block.ty t :=
  ⟨q.extract, q.replace, none, q.read, q.put,
    fun w w' => ∀ {σ} (k : Std.Packing.Part g σ), q.index ≠ k.index → k.read w' = k.read w,
    part_models q⟩

end Lens
end Omegyu.Focus

namespace Omegyu.Binding

open Focus

variable {α β : Type} {S T : (Ty → Type) → Type}

theorem leaf_satisfies (t : Ty) (decode : t.denote → α) :
    (leaf t decode).Satisfies (scalar t decode) :=
  (leaf t decode).satisfies

theorem product_satisfies {l : Binding α S} {r : Binding β T} {P : Law α S} {Q : Law β T}
    (left : l.Satisfies P) (right : r.Satisfies Q) :
    (l.product r).Satisfies (both P Q) :=
  supports_product left right

/-- Repackage a product as a Lean record. The projections need only
recover the original components on the image of the constructor. -/
theorem record_satisfies {b : Binding α S} {P : Law α S} (members : b.Satisfies P)
    (ctor : α → β) (fields : β → α) (inverse : ∀ x, fields (ctor x) = x) :
    ∃ built, record ctor fields inverse (some b) = some built ∧
      built.Satisfies (fun c h get keep => P c h (fields ∘ get) keep) :=
  ⟨_, rfl, by
    intro c p read put frame loc model place keep weaken
    exact (supports_record members ctor fields inverse model place keep weaken).2⟩

end Omegyu.Binding

namespace Omegyu.Components

variable {α β : Type} {S T : (Ty → Type) → Type}

/-- A product exposes a single binding exactly when both sides do.
That binding has the same interpretation as projecting both children. -/
theorem pair_binding (l : Components α S) (r : Components β T) :
    (l.pair r).binding = Binding.pair l.binding r.binding := by
  unfold pair
  split <;> symm <;> assumption

theorem record_binding (make : α → β) (fields : β → α) (inverse : ∀ x, fields (make x) = x)
    (body : Components α S) :
    (record make fields inverse body).binding =
      Binding.record make fields inverse body.binding := by
  unfold record
  split <;> symm <;> assumption

end Omegyu.Components

namespace Omegyu.Storable

/-- The fallback accepts precisely the widths of unsigned words. -/
theorem bits_valid_iff (n : Nat) : (bits (n := n)).handle.isSome = true ↔ n ≤ 256 := by
  by_cases h : n < 257
  · unfold bits
    rw [dite_eq_left h]
    exact iff_of_true rfl (Nat.le_of_lt_succ h)
  · unfold bits
    rw [dite_eq_right h]
    exact iff_of_false Bool.false_ne_true (fun le => h (Nat.lt_succ_of_le le))

/-- Readback, direct access and access through the supplied inline
binding all preserve the full width. -/
theorem bits_access (n : Fin 257) :
    ∃ d : StorageData (BitVec n.val) (.value (.uint n)) (fun V => Focus V (.uint n)),
      bits (n := n.val) = StoragePlan.accept d ∧
      (∀ x, d.ofShape x = x) ∧
      (∀ {V} (p : Ref V (.value (.uint n))), d.store p = Focus.direct p) ∧
      d.components = some (.inline (Binding.leaf (.uint n) id)) := by
  unfold bits
  rw [dite_eq_left n.isLt]
  exact ⟨_, rfl, fun _ => rfl, fun _ => rfl, rfl⟩

end Omegyu.Storable
