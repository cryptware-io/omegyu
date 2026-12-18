namespace Withdraw

def debit (balance amount : Nat) : Option Nat :=
  if amount <= balance then some (balance - amount)
  else none

/-- After a successful debit, the balance left plus the amount paid equals the original balance. -/
theorem conservation (balance amount left : Nat)
    (paid : debit balance amount = some left) :
    left + amount = balance := by
  unfold debit at paid
  split at paid
  next =>
    cases paid
    exact Nat.sub_add_cancel (by assumption)
  next => contradiction

end Withdraw
