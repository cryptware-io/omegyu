/-!
# Solvency of a ledger

Bound the sum for every finite collection of distinct holders. For a
finite key type this includes the entire ledger. No enumeration or
running total is needed in the contract.

With passing controls, starting each claim at one broke `empty`.
Allowing a loss of one unit broke `credit`. Counting a holder twice
broke `replace_one`. Allowing one unbacked unit broke `update`.

With passing controls, claiming one unit on an empty ledger broke
`Totals.empty`. Allowing a missing unit on issuance or a loss on
self-transfer broke `Totals.update` and `Totals.move`.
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

theorem replace_one (who : α)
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

/-- The supply equals the sum of the balances. No finite subset holds
more and some finite subset holds all of it. This works even when
enumerating every possible key is impractical. -/
structure Totals (supply : Nat) (balances : α → Nat) : Prop where
  covers : Covers supply balances
  attained : ∃ xs : List α, xs.Nodup ∧ (xs.map balances).sum = supply

namespace Totals

variable {supply issued : Nat} {before after : α → Nat}

theorem empty (zero : ∀ a, before a = 0) : Totals 0 before :=
  ⟨Covers.empty zero, [], .nil, rfl⟩

/-- A balance and the supply change by the same signed amount.
The witness is extended only in the proof. -/
theorem update (prior : Totals supply before) (who : α)
    (change : after who + supply = before who + issued)
    (others : ∀ a, a ≠ who → after a = before a) : Totals issued after := by
  refine ⟨prior.covers.update who (Nat.le_of_eq change) others, ?_⟩
  obtain ⟨xs, unique, all⟩ := prior.attained
  suffices ∃ ys : List α, ys.Nodup ∧ who ∈ ys ∧ (ys.map before).sum = supply by
    obtain ⟨ys, distinct, mem, total⟩ := this
    have same := Covers.replace_one who others ys distinct mem
    exact ⟨ys, distinct, by omega⟩
  by_cases mem : who ∈ xs
  · exact ⟨xs, unique, mem, all⟩
  have fresh := List.nodup_cons.mpr ⟨mem, unique⟩
  have limit := prior.covers _ fresh
  refine ⟨who :: xs, fresh, List.mem_cons_self, ?_⟩
  simp only [List.map_cons, List.sum_cons] at limit ⊢
  omega

/-- A transfer preserves the total, including a transfer to oneself. -/
theorem move (prior : Totals supply before) (sender recipient : α)
    (same : sender = recipient → after sender = before sender)
    (changed : sender ≠ recipient →
      after sender + after recipient = before sender + before recipient)
    (others : ∀ a, a ≠ sender → a ≠ recipient → after a = before a) :
    Totals supply after := by
  classical
  by_cases eq : sender = recipient
  · subst recipient
    exact prior.update sender (by rw [same rfl]) (fun a ne => others a ne ne)
  let mid := fun a => if a = sender then after a else before a
  have fits : before sender ≤ supply := by
    simpa using prior.covers [sender] (by simp)
  have first : Totals (supply - before sender + after sender) mid :=
    prior.update sender (by simp [mid]; omega) (by intro a h; simp [mid, h])
  apply first.update recipient
  · rw [show mid recipient = before recipient by simp [mid, Ne.symm eq]]
    have := changed eq
    omega
  · intro a ne
    by_cases h : a = sender
    · simp [mid, h]
    · simp [mid, h, others a h ne]

end Totals
end Omegyu.Std
