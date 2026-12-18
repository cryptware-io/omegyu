import Omegyu.Data.Rlp.Law
import Omegyu.Data.Hex
import Tests.Execution.Corpus

/-! Ethereum's RLPTests cover positive, invalid and wire-only inputs. -/

namespace Tests.Execution.RlpTests

open Omegyu Lean System

private def files := ["rlptest.json", "invalidRLPTest.json", "RandomRLPTests/example.json"]

private def item : Json → Except String Rlp
  | .arr xs => return .list (← xs.mapM item).toList
  | .str s => do
    if s.startsWith "#" then
      let some n := (s.drop 1).toString.toNat? | throw "invalid decimal"
      return .uint n
    return .binary s.toUTF8
  | j => return .uint (← j.getNat?)

private def test (j : Json) : Except String Unit := do
  let input ← j.getObjVal? "in"
  let some data := Hex.decode (← j.getObjValAs? String "out") | throw "invalid hex"
  let wire := data.data.toList
  let decoded := Rlp.decode wire
  match input with
  | .str "INVALID" => unless decoded.isNone do throw "accepted invalid RLP"
  | .str "VALID" => unless decoded.isSome do throw "rejected valid RLP"
  | value =>
    let x ← item value
    unless x.encode == some wire do throw "encoding mismatch"
    unless decoded == some x do throw "decoding mismatch"

def run : IO Unit := do
  let base := root / "RLPTests"
  let mut count := 0
  for name in files do
    let path := base / name
    let tests ← IO.ofExcept (← readJson path).getObj?
    for (key, value) in tests do
      IO.ofExcept ((test value).mapError fun e => s!"{name}/{key}: {e}")
      count := count + 1
  IO.println s!"RLPTests: {count} passed"

end Tests.Execution.RlpTests
