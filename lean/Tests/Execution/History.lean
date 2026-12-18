import Tests.Execution.Input
import Tests.Execution.Corpus
import Omegyu.Evm.Prague.History

/-!
# EIP-2935 across a full rotation

Use the history code from a pinned fixture, then feed it distinct
deterministic parent hashes. These are inputs to the block-start
operation, not a chain of validated headers. All reads execute the code
in a metered static frame, including those beyond the opcode's reach.
-/

namespace Tests.Execution.History

open Omegyu Evm

private def hash (height : Nat) : U256 :=
  U256.ofBytes (Keccak.hash (U256.toBytes (BitVec.ofNat 256 height)))

private def query (b : Block) (w : World) (input : ByteArray) (expected : Option U256) :
    Read Unit := do
  let msg : Message := {
    self := Prague.History.address, caller := 100, origin := 100, code := w.executable Prague.History.address,
    data := input, static := true }
  let req : Gas.Request 10000 := ⟨b, w, 0, msg, w, {}⟩
  let .ok answer := Gas.execute Prague.nativeOracle req | throw "missing history answer"
  match expected, answer.result with
  | some h, .returned output _ _ => expectBytes "history lookup" output h.toBytes
  | none, .reverted output => expectBytes "history revert" output .empty
  | _, _ => throw s!"unexpected history outcome at {Hex.encode input}"

private def exercise (initial : World) : Read Unit := do
  expectBytes "history predeploy" (initial.executable Prague.History.address) Prague.History.runtime
  let mut w := initial
  let mut previous := []
  for i in [:8192] do
    let parent := hash i
    previous := parent :: previous
    let b : Block := { number := BitVec.ofNat 256 (i + 1), history := previous.take 256 }
    w ← (Prague.History.recordParent Prague.nativeOracle b w parent).mapError fun _ => "history update"
    if i == 8190 then query b w (U256.toBytes 0) (some (hash 0))
  let b : Block := { number := 8192, history := previous }
  let snapshot := Prague.History.world b
  for i in [1:8192] do
    let height : U256 := BitVec.ofNat 256 i
    let want := hash i
    query b w height.toBytes (some want)
    unless snapshot.sload Prague.History.address (Prague.History.slot i) == want do throw s!"snapshot at {i}"
    unless b.hashAt height == (if i + 256 ≥ 8192 then want else 0) do throw s!"opcode at {i}"
  query b w (U256.toBytes 0) none
  query b w (U256.toBytes 8192) none
  query b w (U256.toBytes 8193) none
  query b w .empty none
  let activated := Prague.History.world b 8192
  query b activated (U256.toBytes 8190) (some 0)
  query b activated (U256.toBytes 8191) (some (hash 8191))

def run : IO Unit := do
  let id := "tests/prague/eip2935_historical_block_hashes_from_state/test_block_hashes.py::" ++
    "test_block_hashes_history[fork_Prague-blockchain_test-single_block_check_blockhash_first]"
  let some c := (← cases).find? (·.id == id) | throw (IO.userError "missing history fixture")
  visit #[c] fun _ fixture => IO.ofExcept do
    let w ← world (← field fixture "pre")
    exercise w
  IO.println "EIP-2935: 8192 updates, 8191 reads, wraparound, range, activation and BLOCKHASH passed"

end Tests.Execution.History
