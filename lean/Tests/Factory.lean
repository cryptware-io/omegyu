import Tests.Stateful

/-!
# Constructors that call their creator

A counter acts as the calling account. The child increments it during
construction and starts its own count from the callback result, an
argument and the endowment. A zero argument reverts after the callback.
The final scenario also creates a child while deploying its parent.
-/

namespace Tests.Factory

open Omegyu Omegyu.Dsl Omegyu.Check Tests.Stateful

def child : Contract :=
  counting.module.deployed "Child" (show Constructor [U256] Unit from fun seed => do
    let n ← (counterOf caller).next
    state.count += seed + n + callvalue
    requireElse (seed != 0) (panicWith 0x01)) (ctorPayable := true)

/-- This test factory accepts arbitrary code and spends its own balance.
Production factories must restrict who can spend it. -/
structure IFactory where
  spawn (init : List UInt8) (value : U256) : Call Address
  salted (init : List UInt8) (salt : U256) (value : U256) : Call Address
  start (init : List UInt8) : Call U256
  cancel (init : List UInt8) : Call Unit
  checked (init : List UInt8) (salt : U256) : Call Address
  deriving Interface

def factory : IFactory.Impl where
  spawn init value := create init value
  salted init salt value := create2 init salt value
  start init := do
    let addr ← create init
    (counterOf addr).next
  cancel init := do
    let _ ← create2 init 0
    panicWith 0x01
  checked init salt := create2 init (salt - 1)

def contract : Contract :=
  (factory.module ++ counting.module).deployed "Factory"

-- Omitting either opcode broke the inventory check. Inverting the
-- literal payment test broke the zero and nonzero examples. The
-- unmodified inventory passed each check in isolation.
example : contract.calls = [.create, .create2, .method ICounter.next.sig] ∧
    contract.pays = true := by decide +kernel

example : Stmt.gather Stmt.paid (create (V := Blank) (ι := .unit) (raw [])).toStmt = [] := rfl
example : Stmt.gather Stmt.paid (create2 (V := Blank) (ι := .unit) (raw []) 0).toStmt = [] := rfl

example : Stmt.gather Stmt.paid (create (V := Blank) (ι := .unit) (raw []) 1).toStmt = [()] :=
  rfl
example : Stmt.gather Stmt.paid (create2 (V := Blank) (ι := .unit) (raw []) 0 1).toStmt =
    [()] := rfl

def attempt (net : Net) (init : ByteArray) (salt : Option U256) (value : U256) :
    Except String (Net × Address) := do
  let (net, outcome) ← match salt with
    | none => net.call alice counterAt IFactory.spawn.sig (init.data.toList, value, ())
    | some x => net.call alice counterAt IFactory.salted.sig (init.data.toList, x, value, ())
  let .returned data := outcome | throw "unexpected factory revert"
  expect "address result size" data.size 32
  return (net, Address.ofWord (U256.ofBytes data))

def constructors : Test :=
  { name := "Compiled factories agree on callbacks, installation, collisions and rollback"
    check := do
      for share in [false, true] do
        let net ← Net.new.deploy contract alice counterAt () (share := share)
        let net := net.fund counterAt 10
        let (net, init) ← net.prepare child (7, ()) share
        let (net, rejecting) ← net.prepare child (0, ()) share
        for salt in [none, some 0, some 42] do
          let target := Evm.Creation.address counterAt 1 init salt
          let start := net.fund target 5
          let (created, addr) ← attempt start init salt 3
          expect "created address" addr target
          expect "nonce" (created.chain.accounts counterAt).nonce 2
          expect "endowment" (created.chain.balance addr) 8
          expect "creator balance" (created.chain.balance counterAt) 7
          expect "tracked child" (created.programs.any (·.address == addr)) true
          let (created, first) ← created.call alice addr ICounter.next.sig ()
          expect "first child call" first (.returned (wordBytes [12]))
          let (_, parent) ← created.call alice counterAt ICounter.next.sig ()
          expect "constructor called creator" parent (.returned (wordBytes [2]))
          if salt.isSome then
            let (collided, noneCreated) ← attempt created init salt 3
            expect "collision" noneCreated 0
            expect "reserved nonce" (collided.chain.accounts counterAt).nonce 3
            let (_, second) ← collided.call alice addr ICounter.next.sig ()
            expect "original child survives" second (.returned (wordBytes [13]))
          let (failed, zero) ← attempt start rejecting salt 3
          expect "reverted" zero 0
          expect "consumed nonce" (failed.chain.accounts counterAt).nonce 2
          expect "endowment returned" (failed.chain.balance counterAt) 10
          let (_, unchanged) ← failed.call alice counterAt ICounter.next.sig ()
          expect "callback rolled back" unchanged (.returned (wordBytes [1]))
          let (poor, unpaid) ← attempt start init salt 11
          expect "unfunded" unpaid 0
          expect "no reservation" (poor.chain.accounts counterAt).nonce 1 }

def transactions : Test :=
  { name := "Factories call new code immediately and roll back installations on parent reverts"
    check := do
      let start ← Net.new.deploy contract alice counterAt ()
      let (start, init) ← start.prepare child (7, ())
      let data := init.data.toList
      let (net, first) ← start.call alice counterAt IFactory.start.sig (data, ())
      expect "same transaction" first (.returned (wordBytes [9]))
      let target := Evm.Creation.address counterAt 1 init none
      let (_, second) ← net.call alice target ICounter.next.sig ()
      expect "next transaction" second (.returned (wordBytes [10]))
      let (rolled, cancelled) ← start.call alice counterAt IFactory.cancel.sig (data, ())
      expect "parent reverted" cancelled (.reverted (Failure.panic 1).data)
      expect "parent nonce restored" (rolled.chain.accounts counterAt).nonce 1
      let (_, addr) ← attempt rolled init (some 0) 0
      expect "same salt can deploy" addr (Evm.Creation.address counterAt 1 init (some 0))
      let (_, invalid) ← start.call alice counterAt IFactory.checked.sig (data, 0, ())
      expect "salt underflow" invalid (.reverted (Failure.panic 0x11).data)
      let (empty, addr) ← attempt start .empty none 0
      expect "empty init" addr (Evm.Creation.address counterAt 1 .empty none)
      expect "empty runtime" (empty.world.account addr).code.size 0
      let (_, large) ← start.call alice counterAt IFactory.spawn.sig
        (List.replicate 49153 0, 0, ())
      expect "oversized input" large (.reverted .empty) }

/-- No callback here. The creator's runtime is unavailable until its
constructor returns. -/
def atBirth : Contract :=
  let ctor : Constructor [Bytes] Unit := fun init => do
    let _ ← create2 init 0
    pure ()
  counting.module.deployed "InitialFactory" ctor

def duringDeploy : Test :=
  { name := "A constructor installs a child before the parent runtime is available"
    check := do
      for share in [false, true] do
        let (net, init) ← Net.new.prepare counter () share
        let net ← net.deploy atBirth alice counterAt (init.data.toList, ()) (share := share)
        let target := Evm.Creation.address counterAt 1 init (some 0)
        expect "creator nonce" (net.chain.accounts counterAt).nonce 2
        expect "installed child" (net.programs.any (·.address == target)) true
        let (net, first) ← net.call alice target ICounter.next.sig ()
        expect "child count" first (.returned (wordBytes [1]))
        let (_, parent) ← net.call alice counterAt ICounter.next.sig ()
        expect "parent count" parent (.returned (wordBytes [1])) }

end Tests.Factory
