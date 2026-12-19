/-!
# Solvency of a ledger

Bound the sum for every finite collection of distinct holders. For a
finite key type this includes the entire ledger. No enumeration or
running total is needed in the contract.

With passing controls, starting each claim at one broke `empty`.
Allowing a loss of one unit broke `credit`. Counting a holder twice
broke `replace_one`. Allowing one unbacked unit broke `update`.
-/

namespace Omegyu.Std

variable {α : Type}

/-- Assets cover all outstanding claims, in the same base units. -/
def Covers (assets : Nat) (owed : α → Nat) : Prop :=
  ∀ holders : List α, holders.Nodup → (holders.map owed).sum ≤ assets

namespace Covers

variable {assets reserve : Nat} {before after : α → Nat}

theorem empty (zero : ∀ holder, before holder = 0) : Covers assets before := by
  intro holders distinct
  clear distinct
  induction holders with
  | nil => simp
  | cons holder tail ih => simpa [zero] using ih

/-- A donation increases the reserve without issuing new claims. -/
theorem credit (covered : Covers assets before) (more : assets ≤ reserve) :
    Covers reserve before :=
  fun holders distinct => Nat.le_trans (covered holders distinct) more

private theorem replace_one (who : α)
    (others : ∀ a, a ≠ who → after a = before a)
    (xs : List α) (distinct : xs.Nodup) (mem : who ∈ xs) :
    (xs.map after).sum + before who = (xs.map before).sum + after who := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · have eq : xs.map after = xs.map before :=
        List.map_congr_left fun x hx => others x (by rintro rfl; contradiction)
      rw [eq]
      omega
    · rw [others a (by rintro rfl; contradiction)]
      have := ih rest mem
      omega

/-- A change to one claim preserves coverage when the change in reserve
covers the change in that claim. This includes withdrawals by a holder
outside the group being measured. -/
theorem update (covered : Covers assets before) (who : α)
    (funded : after who + assets ≤ before who + reserve)
    (others : ∀ a, a ≠ who → after a = before a) :
    Covers reserve after := by
  intro xs distinct
  by_cases mem : who ∈ xs
  · have := replace_one who others xs distinct mem
    have := covered xs distinct
    omega
  · have all := covered (who :: xs) (List.nodup_cons.mpr ⟨mem, distinct⟩)
    have eq : xs.map after = xs.map before :=
      List.map_congr_left fun x hx => others x (by rintro rfl; contradiction)
    rw [eq]
    simp only [List.map_cons, List.sum_cons] at all
    omega

end Covers
end Omegyu.Std
