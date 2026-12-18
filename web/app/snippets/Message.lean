namespace Message

def settle (locked requested : Nat) : Nat :=
  min locked requested

/-- Settlement never pays more than the amount locked. -/
theorem cap (locked requested : Nat) :
    settle locked requested <= locked :=
  Nat.min_le_left _ _

end Message
