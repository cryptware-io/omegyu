import Omegyu.Compile.Emit.Law.Memory

/-!
# The data a call ends with

Every end of a call on the machine carries fewer than `2 ^ 256` bytes
(`Outcome.Short`): `RETURN` and `REVERT` read as many bytes of memory as a
word counts. Native replies carry a checked length.  So does the end of a call a
frame makes (`answer_short`), which is what `RETURNDATASIZE` reports whole
and what `bubble` reverts with.

These are laws of `Evm/Machine.lean` alone, which `Omegyu/Evm/Law/` could
hold.
-/

namespace Omegyu.Evm

/-- The data an end carries counts fewer than `2 ^ 256` bytes. -/
def Outcome.Short : Outcome → Prop
  | .returned data => data.size < 2 ^ 256
  | .reverted data => data.size < 2 ^ 256
  | .failed _ => True

theorem read_range_short (m : Memory) (a n : U256) :
    (m.read (Memory.range a n).1 (Memory.range a n).2).size < 2 ^ 256 := by
  rw [Memory.read, slicePadded_eq_padded]
  simp only [Ir.padded, ByteArray.size, Array.size_ofFn]
  unfold Memory.range
  split
  · exact Nat.two_pow_pos 256
  · exact n.isLt

/-- An operation that ends carries few bytes. -/
theorem perform_short (limits : Limits) (op : Op) (msg : Message) (block : Block) (s : Scene)
    (args : List U256) {out : Outcome}
    (h : limits.perform (op.plan msg block s args) = .halt out) : out.Short := by
  cases op <;> simp only [Op.plan] at h <;> (repeat' split at h) <;>
    simp only [Limits.perform] at h <;> (try split at h) <;> cases h <;>
    simp only [Outcome.Short, read_range_short, ByteArray.size_empty] <;> trivial

/-- A step that ends carries few bytes. -/
theorem step_short {f : Frame} {limits : Limits} {out : Outcome}
    (h : step f limits = .halt out) : out.Short := by
  unfold step at h
  generalize Op.decode f.msg.code f.pc = op at h
  cases hk : op.kind <;> simp only [hk] at h
  · split at h
    · split at h
      · cases h
      · cases h; trivial
    · cases h; trivial
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; trivial
    · cases h; trivial
  · unfold Frame.advance at h
    split at h
    · cases h; trivial
    · cases h
  · split at h
    · unfold Frame.advance at h
      split at h
      · cases h; trivial
      · cases h
    · cases h; trivial
  · unfold Frame.operate at h
    split at h
    · cases h; trivial
    · split at h
      · unfold Frame.advance at h
        split at h
        · cases h; trivial
        · cases h
      · rename_i out' perf
        cases h
        exact perform_short _ _ _ _ _ _ perf
      · cases h

theorem exhausted_short {o : Outcome} (h : o.exhausted = true) : o.Short := by
  cases o <;> simp_all [Outcome.exhausted, Outcome.Short]

/-- A run ends with few bytes. -/
theorem run_short (limits : Limits) :
    ∀ fuel depth start f, (Frame.run limits fuel depth start f).outcome.Short
  | 0, _, _, _ => trivial
  | fuel + 1, depth, start, f => by
    unfold Frame.run
    split
    · exact run_short limits fuel depth start _
    · rename_i data h
      exact step_short h
    · rename_i out _ h
      exact step_short h
    · dsimp only
      split
      · exact run_short limits fuel depth start _
      · rename_i result h
        unfold answer Result.settle at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
              rename_i ex
              exact exhausted_short ex
            · cases h

/-- A call answered ends with few bytes. -/
theorem answer_short {budget : Option Nat} {limits : Limits} {depth fuel : Nat} {block : Block} {msg : Message}
    {world w : World} {outcome : Outcome}
    (h : answer budget depth msg world (fun _ => Frame.run limits fuel (depth + 1) world
      (.enter block msg world)) = .ok (outcome, w)) : outcome.Short := by
  unfold answer Result.settle at h
  split at h
  · cases h; trivial
  · split at h
    · cases h
      unfold Message.noCode
      split
      · exact Nat.two_pow_pos 256
      split
      · next bytes _ =>
        simp only [Outcome.Short, ByteArray.size, List.size_toArray]
        have := bytes.property
        omega
      · exact Nat.two_pow_pos 256
    · split at h
      · cases h
      · cases h
        exact run_short limits fuel (depth + 1) world _

end Omegyu.Evm
