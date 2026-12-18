import Omegyu.Evm.Prague.History
import Omegyu.Evm.Law.Block

/-!
# The history snapshot and its two serving windows

With a passing control, shifting inserts by one broke `slots_read`.
A 255-block limit broke `agrees` and `snapshot`. Writing at genesis
broke `genesis`. Clearing the world on a missing call broke `absent`.
-/

namespace Omegyu.Evm.Prague.History

private theorem distinct {n i : Nat} (older : i < n) (fits : i + 1 < window) :
    slot n ≠ slot (n - (i + 1)) := by
  intro same
  have eq := congrArg BitVec.toNat same
  simp only [slot, window, BitVec.toNat_ofNat] at eq
  unfold window at fits
  omega

private theorem slots_read (n : Nat) (hashes : List U256) (i : Nat)
    (past : i < n) (recent : i < window) :
    (slots n hashes).getD (slot (n - (i + 1))) 0 = hashes[i]?.getD 0 := by
  induction n generalizing hashes i with
  | zero => omega
  | succ n ih =>
    cases hashes with
    | nil => simp [slots]
    | cons hash tail =>
      cases i with
      | zero => simp [slots]
      | succ i =>
        have ne := distinct (n := n) (i := i) (by omega) recent
        rw [slots, Nat.succ_sub_succ_eq_sub, Std.TreeMap.getD_insert,
          ite_eq_right (mt Std.LawfulEqCmp.compare_eq_iff_eq.mp ne)]
        exact ih tail i (by omega) (by omega)

/-- The bytecode's storage read at any eligible height equals the
abstract reply. This includes missing entries and pre-activation zeros. -/
theorem snapshot (b : Block) (height : U256) (activation : Nat)
    (deployed : activation ≤ b.number.toNat) (range : inRange b height) :
    lookup b height activation =
      some ((world b activation).sload address (slot height.toNat)) := by
  have bounds := of_decide_eq_true range
  have active : ¬ b.number.toNat < activation := by omega
  let i := b.number.toNat - height.toNat - 1
  have key : height.toNat = b.number.toNat - (i + 1) := by unfold i; omega
  simp only [lookup, range, ite_true, World.sload, World.account, world, ite_eq_right active,
    Std.TreeMap.getD_insert_self, account]
  conv => rhs; arg 1; arg 2; arg 1; rw [key]
  rw [slots_read _ _ i (by unfold i; omega) (by unfold i; omega), List.getElem?_take]
  split <;> split <;> first | rfl | unfold i at *; omega

/-- Both interfaces agree on every recorded ancestor within 256 blocks. -/
theorem agrees (b : Block) (height : U256) (activation : Nat)
    (recorded : activation ≤ height.toNat + 1)
    (past : height.toNat < b.number.toNat) (recent : b.number.toNat ≤ height.toNat + 256) :
    lookup b height activation = some (b.hashAt height) := by
  have serve : inRange b height := decide_eq_true (And.intro past (by unfold window; omega))
  have inside : 0 < b.number.toNat - height.toNat ∧ b.number.toNat - height.toNat ≤ 256 := by omega
  simp [Block.hashAt, lookup, serve, recorded, inside]

theorem genesis (oracle : Gas.Oracle .prague) (b : Block) (w : World) (parent : U256)
    (first : b.number = 0) : recordParent oracle b w parent = .ok w := by
  simp [recordParent, first]
  rfl

theorem absent (oracle : Gas.Oracle .prague) (b : Block) (w : World) (parent : U256)
    (missing : (w.executable address).isEmpty) : recordParent oracle b w parent = .ok w := by
  simp [recordParent, SystemCall.run, missing]
  rfl

end Omegyu.Evm.Prague.History
