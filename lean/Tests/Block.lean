import Omegyu
import Omegyu.Check
import Tests.Unit

/-!
# Reading the block in constructors, ordinary calls and static calls

The fee recipient uses the high address bit. Every other field has a
distinct value. A later block changes every field except the
chain ID after deployment.
-/

namespace Tests.Block

open Omegyu Omegyu.Dsl Omegyu.Check

structure Snapshot where
  recipient : Address
  height : U256
  time : U256
  network : U256
  randomness : U256
  limit : U256
  fee : U256
  blobFee : U256
  deriving Value

structure Inputs where
  price : U256
  ancestor : Val .bytes32
  versioned : Val .bytes32
  deriving Value

structure IReader where
  observe : View Snapshot
  relay (target : Address) : View Snapshot
  inputs (height : U256) (index : U256) : View Inputs
  forward (target : Address) (height : U256) (index : U256) : View Inputs
  readTx (height : U256) (index : U256) : Call Inputs
  query (target : Address) (height : U256) (index : U256) : Call Inputs
  before (height : U256) : View (Val .bytes32)
  deriving Interface

def reader : IReader.Impl where
  observe := pure (Snapshot.Expr.mk coinbase blockNumber timestamp chainId
    prevRandao gasLimit baseFee blobBaseFee)
  relay target := do
    let other : IReader.Handle _ := ⟨target⟩
    other.observe
  inputs height index := pure (Inputs.Expr.mk gasPrice (blockHash height) (blobHash index))
  forward target height index := do
    let other : IReader.Handle _ := ⟨target⟩
    other.inputs height index
  readTx height index := pure (Inputs.Expr.mk gasPrice (blockHash height) (blobHash index))
  query target height index := do
    let other : IReader.Handle _ := ⟨target⟩
    other.readTx height index
  before height := pure (blockHash (height - 1))

def contract : Contract :=
  let ctor : Action [Address, U256] Unit := fun recipient price => do
    requireElse (gasPrice == price) (panicWith 0x01)
    requireElse (coinbase == recipient) (panicWith 0x01)
  reader.module.deployed "BlockReader" ctor

def first : Evm.Block :=
  { coinbase := 2 ^ 159 + 5, number := 123, timestamp := 901, chainId := 31337
    prevrandao := 2 ^ 255 + 7, gasLimit := 30000001, basefee := 11, blobbasefee := 13 }

def later : Evm.Block :=
  { coinbase := 0x456, number := 124, timestamp := 913, chainId := 31337
    prevrandao := 0xabcd, gasLimit := 30000002, basefee := 15, blobbasefee := 17 }

def checkReads (net : Net) (words : List U256) : Except String Unit := do
  let (net, direct) ← net.call 0xa11ce 0x51 IReader.observe.sig ()
  expect "direct" direct (.returned (wordBytes words))
  let (_, nested) ← net.call 0xa11ce 0x52 IReader.relay.sig (0x51, ())
  expect "static call" nested (.returned (wordBytes words))

def scenario : Test :=
  { name := "block: a constructor and two frames read the current block"
    check := do
      let net ← (Net.new first).deploy contract 0xa11ce 0x51 (first.coinbase, 31, ())
        (tx := { gasPrice := 31 })
      let net ← net.deploy contract 0xa11ce 0x52 (first.coinbase, 0, ())
      checkReads net [2 ^ 159 + 5, 123, 901, 31337, 2 ^ 255 + 7, 30000001, 11, 13]
      checkReads { net with chain := { net.chain with toBlock := later } }
        [0x456, 124, 913, 31337, 0xabcd, 30000002, 15, 17] }

def indexed : Test :=
  { name := "transaction inputs: block window, versioned hashes, price and nested calls"
    check := do
      let history : List U256 := [0xab, 0xcd] ++ List.replicate 253 0 ++ [0xef, 0x99]
      let net ← (Net.new { first with number := 300, history }).deploy contract 0xa11ce 0x51
        (first.coinbase, 17, ()) (tx := { gasPrice := 17 })
      let net ← net.deploy contract 0xa11ce 0x52 (first.coinbase, 0, ())
      let h : U256 := 2 ^ 248 + 5
      let tx : Evm.Transaction := { gasPrice := 987, blobHashes := [h, h + 1] }
      let check (height index past blob : U256) : Except String Unit := do
        let (_, direct) ← net.call 0xa11ce 0x51 IReader.inputs.sig (height, index, ()) (tx := tx)
        let expected := Ended.returned (wordBytes [987, past, blob])
        expect "direct" direct expected
        let (_, nested) ← net.call 0xa11ce 0x52 IReader.forward.sig
          (0x51, height, index, ()) (tx := tx)
        expect "nested static" nested expected
        let (_, ordinary) ← net.call 0xa11ce 0x52 IReader.query.sig
          (0x51, height, index, ()) (tx := tx)
        expect "nested ordinary" ordinary expected
      check 299 0 0xab h
      check 298 1 0xcd (h + 1)
      check 44 2 0xef 0
      check 43 3 0 0
      check 300 0 0 h
      check 301 1 0 (h + 1)
      check (2 ^ 255 + 299) (2 ^ 255) 0 0
      let (_, empty) ← net.call 0xa11ce 0x51 IReader.inputs.sig (299, 0, ())
      expect "no previous transaction inputs" empty (.returned (wordBytes [0, 0xab, 0]))
      let (_, failed) ← net.call 0xa11ce 0x51 IReader.before.sig (0, ())
      expect "index underflow" failed (.reverted (Failure.panic 0x11).data) }

end Tests.Block
