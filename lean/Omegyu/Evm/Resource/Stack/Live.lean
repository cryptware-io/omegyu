import Omegyu.Evm.Resource.Stack.Access

/-!
# Live names at a control-flow join

Two paths can reach the same stack with different names for the same
unknown words. Name each live word by its first stack position. A slot
or account keeps its warmth only if its name is still available or its
address is literal. Repeated occurrences retain their equality.
-/

namespace Omegyu.Evm.Gas.Stack

deriving instance Hashable for Atom

namespace Access

private structure Index where
  find : Atom → Option Nat

private def first : List (Atom × Nat) → Atom → Option Nat
  | [], _ => none
  | (x, i) :: xs, a => if x == a then some i else first xs a

private def positions (xs : List (Atom × Nat)) : Index := ⟨first xs⟩

private def table : List (Atom × Nat) → Std.HashMap Atom Nat
  | [] => {}
  | (x, i) :: xs => (table xs).insert x i

private def indexed (xs : List (Atom × Nat)) : Index :=
  let t := table xs
  ⟨fun a => t[a]?⟩

/-- Kernel reduction can compute the list lookup directly. In compiled
code, build the hash index once and share it across all lookups. -/
@[csimp] private theorem positions_eq_indexed : @positions = @indexed := by
  funext xs
  unfold positions indexed
  congr 1
  funext a
  induction xs with
  | nil => simp [first, table]
  | cons p xs ih =>
    obtain ⟨x, i⟩ := p
    simp only [first, table, Std.HashMap.getElem?_insert, ih]

private theorem locate {xs : List (Atom × Nat)} {x : Atom} {i : Nat}
    (hit : first xs x = some i) : (x, i) ∈ xs := by
  induction xs with
  | nil => simp [first] at hit
  | cons pair xs ih =>
    obtain ⟨a, n⟩ := pair
    rw [first] at hit
    split at hit
    · have eq : a = x := eq_of_beq (by assumption)
      cases eq
      cases hit
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hit)

private theorem present {xs : List (Atom × Nat)} {x : Atom} {i : Nat}
    (mem : (x, i) ∈ xs) : ∃ n, first xs x = some n := by
  induction xs with
  | nil => contradiction
  | cons pair xs ih =>
    obtain ⟨a, n⟩ := pair
    rw [first]
    split
    · exact ⟨_, rfl⟩
    · rcases List.mem_cons.mp mem with eq | tail
      · cases eq; simp_all
      · exact ih tail

private def live (table : Index) : Atom → Option Atom
  | .lit w => some (.lit w)
  | .var i => (table.find (.var i)).map Atom.var

private def both (f : Atom → Option Atom) (p : Atom × Atom) : Option (Atom × Atom) := do
  return (← f p.1, ← f p.2)

/-- Each stack name, warm address and remembered write is visited once
after indexing the stack. Dead identities no longer distinguish paths. -/
def compact (s : Access) : Access :=
  let keep := live (positions s.names.zipIdx)
  { fresh := s.names.length
    names := s.names.map fun x => (keep x).getD x
    slots := s.slots.filterMap keep
    accounts := s.accounts.filterMap keep
    written := s.written.bind (both keep) }

variable {s : Access} {f : Frame} {j : Journal}

theorem Holds.compact (h : s.Holds j f) : s.compact.Holds j f := by
  intro future
  obtain ⟨env, valid⟩ := h.valid
  let env' (i : Nat) := (s.names[i]?.map (Atom.eval env)).getD (future i)
  let keep := live (positions s.names.zipIdx)
  have same : ∀ a b, keep a = some b → b.eval env' = a.eval env := by
    intro a b ok
    cases a with
    | lit w => cases ok; rfl
    | var n =>
      simp only [keep, live, positions, Option.map_eq_some_iff] at ok
      obtain ⟨i, found, rfl⟩ := ok
      have atPos : s.names[i]? = some (.var n) :=
        List.mem_zipIdx_iff_getElem?.mp (locate found)
      simp [Atom.eval, env', atPos]
  refine ⟨env', fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · change s.names.length ≤ i at hi
    simp [env', List.getElem?_eq_none hi]
  · change (s.names.map fun x => (keep x).getD x).map _ = _
    rw [← valid.stack, List.map_map]
    apply List.map_congr_left
    intro a member
    cases a with
    | lit => rfl
    | var n =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨k, found⟩ := present (xs := s.names.zipIdx)
        (x := .var n) (i := i) (List.mem_zipIdx_iff_getElem?.mpr hi)
      have eq : keep (.var n) = some (.var k) := by simp [keep, live, positions, found]
      simpa [Function.comp_def, eq] using same _ _ eq
  · intro a mem
    obtain ⟨x, known, found⟩ := List.mem_filterMap.mp mem
    rw [same _ _ found]
    exact valid.slots _ known
  · intro a mem
    obtain ⟨x, known, found⟩ := List.mem_filterMap.mp mem
    rw [same _ _ found]
    exact valid.accounts _ known
  · intro k v hit
    obtain ⟨⟨a, b⟩, known, kept⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, first, tail⟩ := Option.bind_eq_some_iff.mp kept
    obtain ⟨_, second, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rw [same _ _ first, same _ _ second]
    exact valid.written _ _ known

end Access
end Omegyu.Evm.Gas.Stack
