import Omegyu.Ir.Semantics
import Omegyu.Ir.Law.Changes
import Omegyu.Evm.Law.Like

/-!
# Intermediate stores and the concrete world at callback entry

The change sets are visible to the executable checker. Both regions
record the net effect of a sequence of writes, including restoration
of the initial value. No assumption on the order of keys is needed.
-/

namespace Omegyu.Ir.Machine

open Evm

theorem put_put (m : Machine) (r : Region) (k x y : U256) :
    (m.put r k x).put r k y = m.put r k y := by
  cases r <;> simp [put, Changes.overwrite] <;> funext i <;> split <;> simp_all

private theorem persistent (self : Address) (s : World) (k v i : U256) :
    (s.sstore self k v).sload self i = if i = k then v else s.sload self i := by
  simp [World.sload, World.sstore, World.account_insert, Std.TreeMap.getD_insert,
    Std.LawfulEqCmp.compare_eq_iff_eq, eq_comm (a := i) (b := k)]

private theorem temporary (self : Address) (s : World) (k v i : U256) :
    (s.tstore self k v).tload self i = if i = k then v else s.tload self i := by
  simp [World.tload, World.tstore, Std.TreeMap.getD_insert, Std.LawfulEqCmp.compare_eq_iff_eq, eq_comm (a := i) (b := k)]

theorem snapshot_reads (m : Machine) (self : Address) (i : U256) :
    (m.snapshot self).sload self i = m.world.sload self i ^^^ Changes.delta m.writes i ∧
    (m.snapshot self).tload self i = m.world.tload self i ^^^ Changes.delta m.transientWrites i := by
  unfold snapshot
  let own := { m.world.account self with balance := m.balance }
  let w := { m.world with accounts := m.world.accounts.insert self own }
  let s := Changes.applyTo m.writes (·.sload self) (·.sstore self) w
  have hs := Changes.replay m.writes (·.sload self) (·.sstore self) (persistent self) w i
  have ht := Changes.replay m.transientWrites (·.tload self) (·.tstore self) (temporary self) s i
  have first := Changes.preserve m.writes (·.sload self) (·.sstore self) (·.tload self i)
    (fun _ _ _ => rfl) w
  have second := Changes.preserve m.transientWrites (·.tload self) (·.tstore self) (·.sload self i)
    (fun _ _ _ => rfl) s
  have original : w.sload self i = m.world.sload self i := by
    simp [w, own, World.sload, World.account]
  exact ⟨second.trans (hs.trans (congrArg (· ^^^ _) original)), ht.trans (congrArg (· ^^^ _) first)⟩

theorem snapshot_put (m : Machine) (self : Address) (r : Region) (k v : U256)
    (storage : ∀ i, (m.snapshot self).sload self i = m.storage i)
    (temp : ∀ i, (m.snapshot self).tload self i = m.transient i) :
    let next := m.put r k v
    (∀ i, (next.snapshot self).sload self i = next.storage i) ∧
      (∀ i, (next.snapshot self).tload self i = next.transient i) := by
  have hp (i : U256) := (snapshot_reads m self i).1.symm.trans (storage i)
  have ht (i : U256) := (snapshot_reads m self i).2.symm.trans (temp i)
  constructor
  · intro i
    rw [(snapshot_reads _ self i).1]
    cases r <;> simp only [put, Changes.recorded, hp]
    split <;> simp_all only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · intro i
    rw [(snapshot_reads _ self i).2]
    cases r <;> simp only [put, Changes.recorded, ht]
    split <;> simp_all only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

end Omegyu.Ir.Machine
