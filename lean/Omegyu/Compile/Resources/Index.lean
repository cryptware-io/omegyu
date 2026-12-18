import Omegyu.Compile.Resources

/-!
# Checking unique declarations in one pass

Index declared ceilings and inferred rules by the full typed route.
A successful lookup proves membership in the original declaration.
The hash is only a bucket choice. The key comparison includes the
output, mutability, parameter names and every input restriction.
-/

namespace Omegyu.Resources

private def Route.bucket : Route → UInt64
  | .method sig => hash (signature sig.name sig.params)
  | .receive => 1
  | .short empty => hash (2, empty)
  | .unknown selectors => hash (3, selectors)
  | .within r w => hash (4, r.bucket, w.offset, w.lo, w.hi)

instance : Hashable Route := ⟨Route.bucket⟩

variable {α κ : Type} [DecidableEq κ] [Hashable κ]

structure Index (key : α → κ) (xs : List α) where
  table : Std.HashMap κ α
  unique : (xs.map key).Nodup
  exact : ∀ k x, table[k]? = some x ↔ x ∈ xs ∧ key x = k

namespace Index

variable {key : α → κ} {xs : List α}

theorem has (i : Index key xs) (k : κ) : i.table[k]?.isSome ↔ k ∈ xs.map key := by
  rw [Option.isSome_iff_exists, List.mem_map]
  exact exists_congr (i.exact k)

def insert (i : Index key xs) (x : α) (fresh : i.table[key x]? = none) :
    Index key (x :: xs) where
  table := i.table.insert (key x) x
  unique := List.nodup_cons.mpr ⟨fun mem => by
    have := (i.has _).mpr mem
    simp [fresh] at this, i.unique⟩
  exact k y := by
    rw [Std.HashMap.getElem?_insert, List.mem_cons]
    split
    · rename_i h
      have eq : key x = k := eq_of_beq h
      subst k
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨.inl rfl, rfl⟩
      · rintro ⟨rfl | mem, same⟩
        · rfl
        · have found := (i.exact _ _).mpr ⟨mem, same⟩
          rw [fresh] at found
          contradiction
    · rename_i ne
      rw [i.exact]
      constructor
      · exact fun h => ⟨.inr h.1, h.2⟩
      · rintro ⟨rfl | mem, same⟩
        · exact False.elim (ne (beq_of_eq same))
        · exact ⟨mem, same⟩

def create (key : α → κ) : (xs : List α) → Option (Index key xs)
  | [] => some ⟨{}, by simp, by simp⟩
  | x :: xs => do
    let i ← create key xs
    if fresh : i.table[key x]? = none then some (i.insert x fresh) else none

end Index
end Omegyu.Resources
