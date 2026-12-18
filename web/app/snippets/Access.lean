namespace Access

def update (owner caller old next : Nat) : Nat :=
  if caller = owner then next else old

/-- A caller other than the owner cannot change the value. -/
theorem unchanged (owner caller old next : Nat)
    (foreign : Not (caller = owner)) :
    update owner caller old next = old := by
  simp [update, foreign]

end Access
