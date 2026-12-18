import Omegyu.Data.Word

/-!
# Word identities shared by IR and assembly proofs
-/

namespace Omegyu.U256

theorem sub_eq_zero (x y : U256) : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    have back := congrArg (· + y) h
    simpa [BitVec.sub_add_cancel] using back
  · rintro rfl
    exact BitVec.sub_self x

end Omegyu.U256
