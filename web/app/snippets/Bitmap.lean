namespace Bitmap

def position (index : Nat) : Prod Nat Nat :=
  (index / 256, index % 256)

/-- The word number and bit offset recover the original index. -/
theorem recover (index : Nat) :
    256 * (position index).1 + (position index).2 = index :=
  Nat.div_add_mod index 256

end Bitmap
