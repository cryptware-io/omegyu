import Omegyu.Compile.Contract
import Omegyu.Compile.Lower.Immutable
import Omegyu.Lang.Call
import Tests.Machine

/-!
# Contract creation

The CREATE addresses come from Foundry's `cast compute-address`.
The CREATE2 addresses are examples 0 to 3 and 6 of EIP-1014.
-/

namespace Tests.Creation

open Omegyu Omegyu.Evm

def creator : Address := 0xdeadbeef00000000000000000000000000000000

def addresses : Test :=
  { name := "CREATE addresses at RLP boundaries and CREATE2 examples"
    check := do
      let cases : List (BitVec 64 × Address) :=
        [(0, 0xf2048c36a5536fea3bc71d49ed59f2c65c546eea),
         (1, 0x054dd934335ea61232ae4c051f8bf20e540f8291),
         (127, 0x7feb088e1893d4a1087288d386c07252abb3c02e),
         (128, 0x2297787b25b800d655071345a1d3a7951404b50c),
         (255, 0xc8d17a8bdb6001525f8594e3ca4413d4bd644605),
         (256, 0xa0ddf5980551b5ec83721bcf168785ac3cedb183),
         (65536, 0x57e44db246f8c377c7923969b4067223de875b1c),
         (2 ^ 56, 0x1e994a4a41654176313f4c9fd6e4b8b8f3341ffb),
         (-1, 0x66e93872e94cc56d1da3bb63f81dabd9c1d6c125)]
      for (nonce, expected) in cases do
        expect s!"nonce {nonce}" (Creation.address creator nonce .empty none) expected
      let check (sender : Address) (salt : U256) (code : Array UInt8) (expected : Address) :=
        expect s!"salt {salt}" (Creation.address sender 7 ⟨code⟩ (some salt)) expected
      check 0 0 #[0] 0x4d1a2e2bb4f88f0250f26ffff098b0b30b26bf38
      check creator 0 #[0] 0xb928f69bb1d91cd65274e3c79d8986362984fda3
      check creator 0xfeed000000000000000000000000000000000000 #[0]
        0xd04116cdd17bebe565eb2422f2497e06cc1c9833
      check 0 0 #[0xde, 0xad, 0xbe, 0xef] 0x70f2b2914a2a4b783faefb75f459a580616fcb5e
      check 0 0 #[] 0xe33c0c7f7df4809055c3eba6c09cfe4baf1bd9e0 }

open Tests.Machine

/-- The parent receives init code as calldata. It returns the stack result
followed by exactly the bytes that RETURNDATACOPY sees. -/
def factory (salt : Option U256) (value : Nat) : ByteArray :=
  let pushSalt := match salt with
    | none => []
    | some x => [Op.pushWord x]
  bytesOf ([.calldatasize, push0, lit 7, .calldatacopy] ++ pushSalt ++
    [.calldatasize, lit 7, lit value, if salt.isSome then .create2 else .create,
     push0, .mstore, .returndatasize, push0, lit 32, .returndatacopy,
     .returndatasize, lit 32, .add, push0, .return])

def attempt (init : ByteArray) (salt : Option U256) (value : Nat := 3)
    (dest : Evm.Account := {}) (nonce : BitVec 64 := 1) (depth : Nat := 0)
    (static : Bool := false) (code : ByteArray := factory salt value) : Result :=
  let msg : Message := { self := creator, code, data := init, caller := 11, origin := 12, static }
  let target := Creation.address creator nonce init salt
  let accounts := ({} : World).accounts.insert target dest
  let w : World := { accounts := accounts.insert creator { nonce, code, balance := 10 } }
  Frame.run .machine 500 depth w (.enter {} msg w)

def checkReply (r : Result) (address : Address) (nonce : BitVec 64)
    (balance : U256) (data : ByteArray := .empty) : Except String Unit := do
  expect "reply" (describe r.outcome) (describe (.returned (address.toWord.toBytes ++ data)))
  expect "creator nonce" (r.world.account creator).nonce nonce
  expect "creator balance" (r.world.account creator).balance balance

/-- The constructor records its context, emits one log and returns PUSH0 STOP. -/
def constructorCode : ByteArray :=
  bytesOf [.caller, push0, .sstore, .origin, lit 1, .sstore,
    .callvalue, lit 2, .sstore, .calldatasize, lit 3, .sstore, .address, lit 4, .tstore,
    push0, push0, .log 0, lit 0x5f00, push0, .mstore, lit 2, lit 30, .return]

def installed : Test :=
  { name := "CREATE and CREATE2 preserve constructor effects and install exactly its code"
    check := do
      for salt in [none, some 42] do
        let addr := Creation.address creator 1 constructorCode salt
        let r := attempt constructorCode salt 3 { balance := 6 }
        checkReply r addr 2 7
        let account := r.world.account addr
        expect "child nonce" account.nonce 1
        expect "child balance" account.balance 9
        expect "runtime" account.code.toList [0x5f, 0]
        expect "caller" (r.world.sload addr 0) creator.toWord
        expect "origin" (r.world.sload addr 1) 12
        expect "value" (r.world.sload addr 2) 3
        expect "empty calldata" (r.world.sload addr 3) 0
        expect "transient address" (r.world.tload addr 4) addr.toWord
        expect "logs" (r.world.logs.toList.map (·.address)) [addr]
      checkReply (attempt .empty none) 0x054dd934335ea61232ae4c051f8bf20e540f8291 2 7
      checkReply (attempt ⟨#[0]⟩ (some 0)) 0xb928f69bb1d91cd65274e3c79d8986362984fda3 2 7 }

def failures : Test :=
  { name := "Creation rollback, revert data, depth, collisions and static protection"
    check := do
      let init := bytesOf [lit 4, push0, .sstore, lit 5, push0, .tstore,
        push0, push0, .log 0, lit 0xdead, push0, .mstore, lit 2, lit 30, .revert]
      for salt in [none, some 42] do
        let addr := Creation.address creator 1 init salt
        let r := attempt init salt 3 { balance := 6 }
        checkReply r 0 2 10 ⟨#[0xde, 0xad]⟩
        expect "restored balance" (r.world.account addr).balance 6
        expect "restored nonce" (r.world.account addr).nonce 0
        expect "storage" (r.world.sload addr 0) 0
        expect "transient" (r.world.tload addr 0) 0
        expect "logs" r.world.logs.size 0
        checkReply (attempt init salt 11) 0 1 10
        checkReply (attempt init salt (nonce := -1)) 0 (-1) 10
        checkReply (attempt init salt (depth := callDepth)) 0 1 10
        for dest in [{ nonce := 1 }, { code := ⟨#[0]⟩ }] do
          checkReply (attempt init salt 3 dest) 0 2 10
          checkReply (attempt init salt 3 dest (depth := callDepth)) 0 1 10
        expect "static" (describe (attempt init salt (static := true)).outcome)
          (describe (.failed .staticWrite))
        checkReply (attempt (bytesOf [.invalid]) salt) 0 2 10
        let loop := bytesOf [.jumpdest, push0, .jump]
        expect "fuel" (describe (attempt loop salt).outcome) (describe (.failed .outOfSteps))
        checkReply (attempt loop salt 3 { nonce := 1 }) 0 2 10 }

def sizes : Test :=
  { name := "Creation size limits and forbidden runtime prefix"
    check := do
      let init := fun n => ByteArray.mk (Array.replicate n 0)
      let runtime := fun n => bytesOf [lit n, push0, .return]
      let forbidden := bytesOf [lit 0xef, push0, .mstore8, lit 1, push0, .return]
      for salt in [none, some 42] do
        checkReply (attempt (init 49152) salt) (Creation.address creator 1 (init 49152) salt) 2 7
        expect "oversized init" (describe (attempt (init 49153) salt).outcome)
          (describe (.failed .initCodeSize))
        let addr := Creation.address creator 1 (runtime 24576) salt
        let r := attempt (runtime 24576) salt
        checkReply r addr 2 7
        expect "runtime length" (r.world.account addr).code.size 24576
        checkReply (attempt (runtime 24577) salt) 0 2 10
        checkReply (attempt forbidden salt) 0 2 10 }

private def emit (program : Ir.Code) (share : Bool) (scratch size : Nat) :
    Except String ByteArray := do
  let code := if share then program.optimiseShared { left := Compile.Emit.leftover }
    else program.optimise
  Compile.assembled (← Compile.Emit.emittedChecked code scratch size).1

/-- The same protocol as `factory`, using dynamically allocated buffers. -/
def emittedFactory (salt : Option U256) (share : Bool) : Except String ByteArray := do
  let program : Ir.Code :=
    .alloc 1 (.env .calldatasize) <|
    .calldatacopy (.var 1) (.lit 0) (.env .calldatasize) <|
    .create 2 (.lit 3) (.var 1) (.env .calldatasize) (salt.map .lit) <|
    .returndatasize 3 <|
    .let_ 4 (.bin .add (.lit 32) (.var 3)) <|
    .alloc 5 (.var 4) <|
    .mstore (.var 5) (.var 2) <|
    .returndatacopy (.bin .add (.var 5) (.lit 32)) (.lit 0) (.var 3) <|
    .ret (.var 5) (.var 4)
  emit program share 64 0

def emitted : Test :=
  { name := "Compiled factories install code, preserve revert bytes and enforce creation faults"
    check := do
      let revertCode := bytesOf [lit 0xdead, push0, .mstore, lit 2, lit 30, .revert]
      for salt in [none, some 42] do
        for share in [false, true] do
          let code ← emittedFactory salt share
          let addr := Creation.address creator 1 constructorCode salt
          let r := attempt constructorCode salt (code := code)
          checkReply r addr 2 7
          expect "runtime" (r.world.account addr).code.toList [0x5f, 0]
          expect "value" (r.world.sload addr 2) 3
          checkReply (attempt revertCode salt (code := code)) 0 2 10 ⟨#[0xde, 0xad]⟩
          expect "static" (describe (attempt .empty salt (static := true) (code := code)).outcome)
            (describe (.failed .staticWrite))
          let large := ByteArray.mk (Array.replicate 49153 0)
          expect "init size" (describe (attempt large salt (code := code)).outcome)
            (describe (.failed .initCodeSize)) }

/-- The constructor embeds its creator, its endowment and a computed word
in the code. The runtime reads all three in a different order. -/
def withValues (share : Bool) : Except String (ByteArray × ByteArray) := do
  let runtime ← emit
    (Compile.Immutable.read 2 1 <|
     Compile.Immutable.read 0 2 <|
     Compile.Immutable.read 1 3 <|
     Compile.storeWords 0 [.var 1, .var 2, .var 3] (.ret (.lit 0) (.lit 96))) share 96 0
  let ctor ← emit (Compile.Immutable.install runtime.size
    [.env .caller, .env .callvalue, .bin .add (.env .callvalue) (.lit 7)])
    share (runtime.size + 96) runtime.size
  return (ctor ++ runtime, runtime)

def immutables : Test :=
  { name := "Deployed code retains constructor values across calls from other senders"
    check := do
      for share in [false, true] do
        let (creation, code) ← withValues share
        let init := creation ++ Omegyu.wordBytes [42]
        for value in ([0, 3] : List U256) do
          let addr := Creation.address creator 1 init none
          let r := attempt init none value.toNat
          checkReply r addr 2 (10 - value)
          let image := code ++ Omegyu.wordBytes [creator.toWord, value, value + 7]
          expect "installed bytes" (r.world.account addr).code image
          let msg := callOf r.world addr.toNat
          let reply := execute 500 {} msg r.world
          expect "read back" (describe reply.outcome)
            (describe (.returned (Omegyu.wordBytes [value + 7, creator.toWord, value]))) }

def tests : List Test := [addresses, installed, failures, sizes, emitted, immutables]

end Tests.Creation
