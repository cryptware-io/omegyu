import Tests.Gas.Bounds
import Omegyu.Data.Hex
import Lean.Data.Json

/-! Emit the metered Prague fixtures for scripts/meter.py. -/

open Lean Omegyu Evm Evm.Gas Tests.Gas.Transaction

private def hex (data : ByteArray) : String := "0x" ++ Hex.encode data

private def addr (a : Address) : String := hex (a.toWord.toBytes.extract 12 32)

private def access (p : Address × List U256) : Json :=
  Json.mkObj [("address", toJson (addr p.1)),
    ("storageKeys", toJson (p.2.map fun key => hex key.toBytes))]

private def sampleJson (s : Sample) : Json :=
  let t := s.input
  let r := s.receipt
  let output := match r.answer with
    | ⟨_, .returned bytes .., _⟩ | ⟨_, .reverted bytes, _⟩ => some (hex bytes)
    | ⟨_, .failed _, _⟩ => none
  let trace := r.events.filterMap fun e => match e with
    | .instruction depth pc stack memory cost => some [depth + 1, pc, stack, memory, cost]
    | _ => none
  Json.mkObj [
    ("value", toJson t.value.toNat), ("output", toJson output),
    ("name", toJson s.name), ("gas", toJson t.gas), ("sender", toJson (addr t.sender)),
    ("to", toJson (t.to.map addr)), ("data", toJson (hex t.data)), ("code", toJson (hex s.code)),
    ("child", toJson (hex s.child)), ("balance", toJson s.balance.toNat),
    ("budget", toJson t.budget), ("price", toJson t.tx.gasPrice.toNat), ("access", toJson (t.access.map access)),
    ("address", toJson (addr r.target)), ("gasUsed", toJson r.gasUsed),
    ("status", toJson r.success), ("stack", toJson r.stack), ("memory", toJson r.memory),
    ("targetBalance", toJson (r.settled.account r.target).balance.toNat),
    ("targetCode", toJson (hex (r.settled.account r.target).code)),
    ("trace", toJson trace)]

/-- Geth applies Prague system calls even when the sample transaction
doesn't touch a system account. Use the deployed contracts in the pinned
mainnet fixture and omit the accounts specific to that test. -/
private def systemAccounts : IO Json := do
  let file := "testdata/ethereum/Prague/blockchain_tests/for_prague/prague/" ++
    "eip2935_historical_block_hashes_from_state/eip_mainnet/eip_2935.json"
  let doc ← IO.ofExcept <| Json.parse (← IO.FS.readFile file)
  let [(_, entry)] := (← IO.ofExcept doc.getObj?).toList
    | throw (IO.userError "expected one Prague mainnet case")
  let pre ← IO.ofExcept (entry.getObjVal? "pre")
  let addresses := ["0x0000f90827f1c53a10cb7a02335b175320002935",
    "0x0000bbddc7ce488642fb579f8b00f3a590007251", "0x00000961ef480eb55e80d19ad83579a64c007002",
    "0x000f3df6d732807ef1319fb7b8bb8522d0beac02"]
  return Json.mkObj (← addresses.mapM fun a => do pure (a, ← IO.ofExcept (pre.getObjVal? a)))

def main (args : List String) : IO Unit := do
  let samples ← IO.ofExcept (show Except String (List Sample) from do
    if args == ["--wrapped"] then return ← Tests.Gas.Bounds.wrappedHistory
    unless args.isEmpty do throw "usage: Meter.lean [--wrapped]"
    return (← totals) ++ (← Tests.Gas.Transaction.cases) ++ (← nested))
  let data := Json.mkObj [("system", ← systemAccounts), ("samples", toJson (samples.map sampleJson))]
  IO.println data.compress
