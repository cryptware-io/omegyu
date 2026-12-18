import Lean.Data.Json
import Omegyu.Data.Hex
import OmegyuNative
import Omegyu.Data.Rlp

/-! Typed readers for execution-specs data. Never narrow JSON quantities by truncation. -/

namespace Tests.Execution

open Lean Omegyu Evm

abbrev Read := Except String

def field (j : Json) (key : String) := j.getObjVal? key
def text (j : Json) (key : String) := j.getObjValAs? String key
def items (j : Json) (key : String) := field j key >>= Json.getArr?

def hex (s : String) : Read ByteArray := do
  let some bs := Hex.decode s | throw "malformed hex bytes"
  return bs

def bytes (j : Json) (key : String) : Read ByteArray := text j key >>= hex

def quantity (s : String) : Read Nat := do
  unless s.startsWith "0x" && s.length > 2 do throw s!"invalid quantity {s}"
  let digits := (s.drop 2).toString
  let data ← hex (if digits.length % 2 == 0 then digits else "0" ++ digits)
  return data.foldl (fun n b => n * 256 + b.toNat) 0

def nat (j : Json) (key : String) : Read Nat := text j key >>= quantity

def fit (w n : Nat) : Read (BitVec w) := do
  if n < 2 ^ w then return BitVec.ofNat w n
  throw s!"{n} does not fit {w} bits"

def word (j : Json) (key : String) : Read U256 := nat j key >>= fit 256

def address (s : String) : Read Address := do
  unless s.length = 42 do throw s!"invalid address {s}"
  fit 160 (← quantity s)

def addr (j : Json) (key : String) : Read Address := text j key >>= address

def addrBytes (a : Address) := a.toWord.toBytes.extract 12 32

def encode (x : Rlp) : Read ByteArray := do
  let some wire := x.encode | throw "RLP length overflow"
  return wire.toByteArray

def expectBytes (label : String) (actual expected : ByteArray) : Read Unit := do
  unless actual == expected do
    throw s!"{label}: expected {Hex.encode expected}, got {Hex.encode actual}"

def readAccount (j : Json) : Read Account := do
  let mut storage := ({} : Account).storage
  for (k, v) in ← (← field j "storage").getObj? do
    let slot ← fit 256 (← quantity k)
    let value ← fit 256 (← quantity (← v.getStr?))
    if value != 0 then storage := storage.insert slot value
  return {
    balance := ← word j "balance", nonce := ← fit 64 (← nat j "nonce"),
    code := ← bytes j "code", storage }

def world (alloc : Json) : Read World := do
  let mut accounts := ({} : World).accounts
  for (key, j) in ← alloc.getObj? do
    accounts := accounts.insert (← address key) (← readAccount j)
  return { accounts }

/-- EIP-7691 raises the target to six blobs and the maximum to nine. -/
def targetBlobGas : Nat := 6 * Fork.prague.fees.blobGas
def maxBlobGas : Nat := 9 * Fork.prague.fees.blobGas

/-- EIP-4844 fake_exponential with the Prague update fraction. Stop with an
error if the fee cannot be represented by the EVM block input. -/
def blobFee (excess : Nat) : Read U256 := do
  let denominator := 5007716
  let mut acc := denominator
  let mut sum := 0
  -- A representable result requires excess / denominator < 256.
  -- Beyond term 512 the ratio is below one half.
  for i in [1:1025] do
    if acc == 0 then return ← fit 256 (sum / denominator)
    sum := sum + acc
    if sum ≥ denominator * 2 ^ 256 then throw "blob price exceeds 256 bits"
    acc := acc * excess / (denominator * i)
  throw "blob price series did not converge"

def chainId (j : Json) : Read U256 := do word (← field j "config") "chainid"

/-- State tests have no header chain. Their BLOCKHASH convention is
Keccak of the decimal height, in the EVM's parent-first order. -/
private def history (number : Nat) : List U256 :=
  (List.range (min number 256)).map fun i =>
    U256.ofBytes (Keccak.hash (toString (number - 1 - i)).toUTF8)

def environment (j : Json) : Read Block := do
  let env ← field j "env"
  let number ← word env "currentNumber"
  return {
    number, history := history number.toNat, timestamp := ← word env "currentTimestamp",
    chainId := ← chainId j, basefee := ← word env "currentBaseFee",
    blobbasefee := ← blobFee (← nat env "currentExcessBlobGas"),
    gasLimit := ← word env "currentGasLimit", prevrandao := ← word env "currentRandom",
    coinbase := ← addr env "currentCoinbase" }

end Tests.Execution
