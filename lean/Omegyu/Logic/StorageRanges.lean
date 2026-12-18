import Omegyu.Logic.StorageWindow
import Std.Data.HashMap

/-!
# Union of storage reservations

Every window starts at offset zero. Windows with the same region and
preimage are therefore nested. Keep their maximum extent before hashing
and sorting, without enumerating the offsets of any window.
-/

namespace Omegyu.Slot.Window

local instance : Hashable Region where
  hash
    | .persistent => 0
    | .transient => 1

private abbrev Index := Std.HashMap (Region × List U256) Nat

private def add (m : Index) (x : Window) : Index :=
  let k := (x.region, x.input)
  m.insert k (max x.size (m.getD k 0))

private theorem union (xs : List Window) (m : Index) (r : Region) (ws : List U256) (i : Nat) :
    i < (xs.foldl add m).getD (r, ws) 0 ↔
      i < m.getD (r, ws) 0 ∨ footprint xs r ws i := by
  induction xs generalizing m with
  | nil => simp [footprint]
  | cons x xs ih =>
    have cons : footprint (x :: xs) r ws i ↔
        (x.region = r ∧ x.input = ws ∧ i < x.size) ∨ footprint xs r ws i := by
      simp [footprint, or_and_right, exists_or]
    rw [List.foldl_cons, ih, cons]
    simp only [add, Std.HashMap.getD_insert, beq_iff_eq, Prod.mk.injEq]
    by_cases h : x.region = r ∧ x.input = ws
    · have lt_max (a b : Nat) : i < max a b ↔ i < a ∨ i < b := by omega
      simp [h.1, h.2, lt_max, or_assoc, or_left_comm]
    · rw [ite_eq_right h]
      grind

private def windows (m : Index) : List Window :=
  m.toList.map fun ((r, ws), n) => ⟨r, ws, n⟩

private theorem windows_iff (m : Index) (r : Region) (ws : List U256) (i : Nat) :
    footprint (windows m) r ws i ↔ i < m.getD (r, ws) 0 := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  constructor
  · rintro ⟨w, mem, hr, hw, hi⟩
    obtain ⟨⟨⟨r', ws'⟩, n⟩, found, rfl⟩ := List.mem_map.mp mem
    subst r ws
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some.mp found]
    exact hi
  · cases h : m[(r, ws)]? with
    | none => simp
    | some n =>
      intro hi
      exact ⟨_, List.mem_map.mpr ⟨((r, ws), n),
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h, rfl⟩, rfl, rfl, hi⟩

def compact (xs : List Window) : List Window :=
  windows (xs.foldl add ∅)

theorem compact_footprint (xs : List Window) : footprint (compact xs) = footprint xs := by
  funext r ws i
  apply propext
  rw [compact, windows_iff, union, Std.HashMap.getD_empty]
  simp

end Omegyu.Slot.Window
