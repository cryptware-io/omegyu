import Tests.Recursive
import Omegyu.Dsl.Packing
import Omegyu.Std.Storage.Packing.Indexed.Capacity

/-!
# Checked node references in shared words

A 16-bit link and a checked 64-bit index take 81 bits with the tag.
Exercise three links per word, a partial final word in both storage
regions and a shorter replacement in persistent storage.
-/

namespace Tests.Recursive.Chains

open Omegyu Omegyu.Dsl Omegyu.Check

mutual
  inductive First where
    | empty
    | step (x : U16) (rest : Second)

  inductive Second where
    | next (x : U16) (rest : First)
end

deriving instance Storable for First, Second

example : First.nodeFormat.stop 0 = 82 := rfl
example : First.nodeFormat.indexed.perWord = 3 := rfl

/-- No allocation with gaps or mixed group sizes can fit more nodes. -/
example (n k : Nat) : First.nodeFormat.request.Batch First.nodeFormat.side n k ↔ n ≤ k * 3 := by
  rw [← First.nodeFormat.indexed_words]
  exact Std.Packing.Indexed.shared_words _ n k

example {V : Ty → Type} : Second.Build V := .next 5 (.step 6 (.next 7 .empty))

structure State where
  chain : AtSlot 6 (Chain U16)
  scratch : AtSlot 6 (Chain U16) .transient
  deriving Storage

def sum : Action.On (Chain U16) [] U16 := fun xs =>
  xs.fold { nil := pure 0, link := fun x tail => pure (x + tail) }

def head : Action [] U16 :=
  State.store.chain.cases { nil := pure 0, link := fun x _ => pure x }

def make : Action [U16] Unit := fun x =>
  State.store.scratch.build (.link x (.link 5 (.link 4 (.link 3 (.link 2 (.link 1 .nil))))))

def contract : Contract := (Module.ofMethods [
  .procedure "store" [Chain U16] fun x => State.store.chain.set x,
  .procedure "make" [U16] make,
  .view "head" [] U16 head,
  .view "sum" [] U16 (sum State.store.chain),
  .view "scratch" [] U16 (sum State.store.scratch)
]).deployed "Chains"

def sample (n : U16) : Chain U16 :=
  .link n (.link 5 (.link 4 (.link 3 (.link 2 (.link 1 .nil)))))

def input (nodes : (Ty.of (Chain U16)).denote) : ByteArray :=
  calldata "store" [Chain U16] (Values.encode [Chain U16] (nodes, ()))

example : (Chain.nodeFormat (α := U16)).stop 0 = 81 := rfl

def scenario : Test :=
  { name := "recursive: shared words, a partial last word, replacement and rollback"
    check := do
      let d ← deploy contract 1 111
      let (d, stored) ← call d 1 (input (toVal (sample 6)))
      expect "installed" stored (.returned default)
      let (d, built) ← call d 1 (calldata "make" [.u16] [8])
      expect "transient build" built (.returned default)
      let base := U256.ofBytes (Keccak.hash (wordBytes [6]))
      expect "logical length" (d.world.sload d.address 6) 7
      expect "transient length" (d.world.transient.getD (d.address, 6) 0) 7
      let words : List U256 :=
        [(3 <<< 81) ||| (131077 <<< 162), 262151 ||| (393225 <<< 81) ||| (524299 <<< 162),
         655373, 0, 0, 0, 0]
      for (w, i) in words.zipIdx do
        let slot := base + BitVec.ofNat 256 i
        expect "persistent" (d.world.sload d.address slot) w
        expect "transient" (d.world.transient.getD (d.address, slot) 0) (if i == 2 then 655377 else w)
      let bad : List (Chain.Node U16) := [.nil, .link 19 0, .link 57 1, .link 12 3]
      let (d, failed) ← call d 1 (input (toVal bad))
      expect "failure after a full word" failed (.reverted (Failure.panic invalidTag).data)
      for (name, n) in [("sum", 21), ("head", 6), ("scratch", 23)] do
        let (_, actual) ← call d 1 (calldata name [] [])
        expect name actual (.returned (wordBytes [n]))
      let (d, smaller) ← call d 1 (input (toVal (Chain.link (42 : U16) .nil)))
      expect "replacement" smaller (.returned default)
      expect "short count" (d.world.sload d.address 6) 2
      expect "cleared top lane" (d.world.sload d.address base) (85 <<< 81)
      let (_, result) ← call d 1 (calldata "sum" [] [])
      expect "short sum" result (.returned (wordBytes [42])) }

end Tests.Recursive.Chains
