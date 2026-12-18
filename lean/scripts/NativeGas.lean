import Lean.Data.Json
import Omegyu.Data.Hex
import OmegyuNative
import Tests.Gas.Native
import Tests.Precompile

/-!
Run against a disposable Prague Anvil. Check actual STATICCALL charges
at the tariff, a gas short, and with excess gas. Emit typed transactions
for independent checks of receipts and return data.
-/

open Lean Omegyu Evm Evm.Gas Prague.Precompile Tests.Gas.Native Tests.Gas.Transaction

-- The node is only a second implementation for this differential check.
namespace Client

private def hex (bs : ByteArray) : String := "0x" ++ Hex.encode bs

/-- Copy the input before measuring. Two GAS readings surround four
two-gas instructions, two PUSHes, a warm STATICCALL and the second GAS.
Return both readings, the success bit, and all the return data. -/
private def code (a : Address) (gas : Nat) : ByteArray :=
  let z := Op.push 0 0
  let ops : List Op := [
    .calldatasize, z, z, .calldatacopy,
    .gas, z, z, .calldatasize, z, .push 20 a.toWord, .push 32 (BitVec.ofNat 256 gas),
    .staticcall, .gas,
    z, .mstore, .push 1 32, .mstore, .push 1 64, .mstore,
    .returndatasize, z, .push 1 96, .returndatacopy,
    .returndatasize, .push 1 96, .add, z, .return ]
  ops.foldl (fun out op => out ++ op.encode) .empty

structure Observation where
  success : Bool
  used : Nat
  output : ByteArray

/-- Use an explicit port on loopback. Requires a Prague node with
eth_call state overrides, such as Anvil. -/
def observe (port : UInt16) (target : Address) (input : ByteArray) (grant : Nat) :
    IO Observation := do
  unless target ∈ Fork.prague.system.precompiles ∧ grant < 2 ^ 256 do
    throw (IO.userError "expected an active Prague address and a word-sized gas grant")
  let probe := "0x000000000000000000000000000000000000fffe"
  let msg := Json.mkObj [("to", toJson probe), ("data", toJson (hex input))]
  let state := Json.mkObj [(probe, Json.mkObj [("code", toJson (hex (code target grant)))])]
  let req := Json.mkObj [("jsonrpc", toJson "2.0"), ("id", toJson 1), ("method", toJson "eth_call"),
    ("params", toJson [msg, toJson "latest", state])]
  let res ← IO.Process.output {
    cmd := "curl"
    args := #["-q", "--max-time", "15", "--noproxy", "*", "-fsS", "-H",
      "Content-Type: application/json", "--data-binary", "@-", s!"http://127.0.0.1:{port}"]
  } (some req.compress)
  unless res.exitCode = 0 do throw (IO.userError res.stderr)
  let json ← IO.ofExcept (Json.parse res.stdout)
  let .ok raw := json.getObjValAs? String "result" | throw (IO.userError json.compress)
  let some bytes := Hex.decode raw | throw (IO.userError "invalid RPC hex")
  unless bytes.size ≥ 96 do throw (IO.userError "missing probe output")
  let word (start : Nat) := (U256.ofBytes (bytes.extract start (start + 32))).toNat
  let available := word 64 - 114
  let used := available - (word 0 + 2)
  unless grant ≤ cap available ∧ word 0 + 2 ≤ available ∧ used ≤ grant ∧ word 32 ≤ 1 do
    throw (IO.userError "invalid measurement or insufficient gas in eth_call")
  return ⟨word 32 = 1, used, bytes.extract 96 bytes.size⟩

end Client

private def point : ByteArray := ⟨#[192]⟩ ++ zeros 47

private def kzgInput : ByteArray :=
  wordBytes [0x010657f37554c781402a22917dee2f75def7ab966d7b770905398eba3c444014, 0, 0] ++
    point ++ point

private def inputs : List (Address × ByteArray × Bool) := [
  (1, abc, true), (1, wordBytes [1, 27, 1, 1], true),
  (2, .empty, true), (2, abc, true), (2, zeros 33, true),
  (3, abc, true), (3, zeros 32, true), (3, zeros 33, true),
  (4, .empty, true), (4, zeros 65, true),
  (5, .empty, true), (5, wordBytes [1, 1, 1] ++ ⟨#[3, 2, 5]⟩, true),
  (5, wordBytes [65, 34, 3] ++ zeros 65 ++ ⟨#[0x80]⟩, true),
  (5, wordBytes [96, 40, 1], true),
  (5, wordBytes [128, 2, 128] ++ zeros 128 ++ ⟨#[0x80]⟩, true),
  (5, wordBytes [1024, 1, 1] ++ zeros 1023 ++ ⟨#[3, 5, 7]⟩, true),
  (5, wordBytes [1025, 1, 1] ++ zeros 1024 ++ ⟨#[3, 5, 7]⟩, true),
  (5, wordBytes [1, 1025, 1] ++ ⟨#[3]⟩ ++ zeros 1024 ++ ⟨#[5, 7]⟩, true),
  (5, wordBytes [1, 1, 1025] ++ ⟨#[3, 5]⟩ ++ zeros 1024 ++ ⟨#[7]⟩, true),
  (6, .empty, true), (6, wordBytes [1, 2, 1, 2, 0], true), (6, wordBytes [1], false),
  (7, .empty, true), (7, wordBytes [1, 2, 3], true), (7, wordBytes [-1], false),
  (8, .empty, true), (8, zeros 192, true), (8, zeros 384, true), (8, abc, false),
  (8, wordBytes [-1] ++ zeros 160, false),
  (9, zeros 213, true), (9, ⟨#[0, 0, 1, 2]⟩ ++ zeros 208 ++ ⟨#[1]⟩, true),
  (9, zeros 212, false), (9, zeros 212 ++ ⟨#[2]⟩, false),
  (10, kzgInput, true), (10, zeros 192, false), (10, abc, false),
  (11, zeros 256, true), (12, zeros 160, true), (13, zeros 512, true),
  (14, zeros 288, true), (15, zeros 384, true), (16, zeros 64, true),
  (17, zeros 128, true), (15, .empty, false) ]

private def probe (port : UInt16) (target : Address) (bs : ByteArray) (valid : Bool) :
    IO Nat := do
  let some tariff := table.quote target bs | throw (IO.userError "inactive target")
  let grants := match tariff with
    | .malformed => [100000]
    | .charge fee _ => if fee = 0 then [0, 129] else [fee - 1, fee, fee + 129]
  for g in grants do
    let observed ← Client.observe port target bs g
    let t := root target bs g
    -- Measure the child grant directly. A transaction with this exact
    -- grant can fall below the EIP-7623 floor before entering the child.
    let request : Gas.Request g := ⟨{}, initial, 0, t.message target .empty, initial, {}⟩
    let .ok r := Gas.execute Prague.nativeOracle request
      | throw (IO.userError "missing result")
    let (success, data) := match r.result.visible with
      | .returned out => (true, out)
      | .reverted out => (false, out)
      | .failed _ => (false, ByteArray.empty)
    let expected := match tariff with
      | .malformed => false
      | .charge fee _ => valid && fee ≤ g
    unless expected == observed.success && observed.success == success &&
        observed.used == g - r.left && observed.output == data do
      let context := s!"target {target.toNat}, length {bs.size}, grant {g}, expected {expected}"
      let measured := s!"Anvil {observed.success} {observed.used}, Lean {success} {g - r.left}"
      throw (IO.userError s!"{context}, {measured}")
  return grants.length

private structure Example where
  input : ByteArray
  expected : ByteArray
  charges : List Nat

private def power (width gas : Nat) : Example :=
  let sig := Tests.Precompile.INative.powMod.sig
  let base := List.replicate (width - 1) 0 ++ [3]
  let args := Values.encode sig.params (base, [5], [7], ())
  ⟨(Omegyu.Request.method sig args).data, wordBytes (Values.encode [.bytes] ([5], ())), [gas]⟩

private def hex (b : ByteArray) : Json := toJson ("0x" ++ Hex.encode b)

/-- Use the previous transaction's settled world for each subsequent
deployment and call, including the sender's creation nonce. -/
private def measureExamples (start : Evm.World) (c : Contract)
    (examples : List Example) : IO (Json × Evm.World) := do
  let image ← IO.ofExcept (Compile.compile c)
  let d ← IO.ofExcept (Tests.Gas.Transaction.run start (tx none image.creation))
  unless d.success do throw (IO.userError "failed deployment")
  let mut world := d.settled
  let mut calls := #[]
  for e in examples do
    let t := tx (some d.target) e.input
    for _ in [:2] do
      let .ok r := Gas.transact Prague.nativeOracle t {} world | throw (IO.userError "missing result")
      unless r.success && output r == e.expected && r.usage.external.map External.used == e.charges do
        throw (IO.userError s!"wrong {c.name} result or native gas for {e.input.size} bytes")
      calls := calls.push (Json.mkObj [("input", hex e.input), ("output", hex e.expected),
        ("gas", toJson r.gasUsed)])
      world := r.settled
  return (Json.mkObj [("name", toJson c.name), ("creation", hex image.creation),
    ("address", hex (d.target.toWord.toBytes.extract 12 32)), ("gas", toJson d.gasUsed),
    ("calls", toJson calls)], world)

def main (args : List String) : IO Unit := do
  let some number := args.head?.bind String.toNat? | throw (IO.userError "expected Anvil port")
  let port := UInt16.ofNat number
  let mut count := 0
  for (a, bs, valid) in inputs do
    count := count + (← probe port a bs valid)
  let (hash, next) ← measureExamples initial Examples.DoubleHash.contract
    [⟨hashInput, double, [72, 72]⟩]
  let (modexp, _) ← measureExamples next Tests.Precompile.contract
    [power 1 200, power 1024 10922, power 1025 11094]
  IO.println (Json.mkObj [("probes", toJson count), ("examples", toJson [hash, modexp])]).compress
