import Omegyu.Compile.Contract
import Omegyu.Dsl.Notation
import Omegyu.Evm.Creation

/-! # Typed creation and CREATE3

A blueprint binds the constructor types to a successfully compiled or
linked image. Resolution happens once while assembling the parent.
Raw creation accepts complete init code. The relay is the constructor's
caller, so pass beneficiaries and owners explicitly.
-/

namespace Omegyu

open Dsl

namespace Create3

/-- Solady and Solmate use this fixed relay. Its eight-byte runtime
copies calldata to memory and runs CREATE with the received value. -/
def relay : List UInt8 :=
  [0x67, 0x36, 0x3d, 0x3d, 0x37, 0x36, 0x3d, 0x34, 0xf0, 0x3d, 0x52, 0x60, 8, 0x60, 24, 0xf3]

def proxy (factory : Address) (salt : U256) : Address :=
  Evm.Creation.address factory 0 ⟨relay.toArray⟩ (some salt)

def child (intermediate : Address) : Address :=
  Evm.Creation.address intermediate 1 .empty none

def predict (factory : Address) (salt : U256) := child (proxy factory salt)

variable {V : Ty → Type}

def addressOf (bytes : Expr V .bytes) : Expr V .address :=
  .un .uintToAddress (.resize bytes.keccak.asWord)

def target (intermediate : Expr V .address) : Expr V .address :=
  let encoded := (Expr.un .addressToUint intermediate).packBE
  addressOf (raw [0xd6, 0x94] ++ encoded ++ raw [1])

/-- Compute the address in contract code, before deployment. -/
def atSalt (factory : Expr V .address) (salt : Expr V .u256) : Expr V .address :=
  let sender := (Expr.un .addressToUint factory).packBE
  let hash := Keccak.hash ⟨relay.toArray⟩
  target (addressOf (raw [0xff] ++ sender ++ salt.packBE ++ raw hash.data.toList))

inductive Error where
  | RelayUnavailable
  | AddressOccupied
  | DeploymentFailed
  deriving Errors

end Create3

/-- Revert the entire operation on failure, including the relay
creation. A successful result always has nonempty runtime code. -/
def create3 {V} {ι : Operand} (init : Expr V .bytes) (salt : Expr V .u256)
    (value : Expr V .u256 := .const 0) : Code V ι (Expr V .address) := do
  let relay ← create2 (raw Create3.relay) salt
  require relay != 0 else Create3.Error.revert .RelayUnavailable
  let target ← val (Create3.target relay)
  let occupied ← hasCode target
  require target != 0 && !occupied else Create3.Error.revert .AddressOccupied
  require (← rawCall relay init value) else Create3.Error.revert .DeploymentFailed
  require (← hasCode target) else Create3.Error.revert .DeploymentFailed
  return target

/-- The checked build of a contract with its own runtime, or a constructor
linked to an explicitly selected runtime such as an ERC-1967 proxy. -/
structure Blueprint (c : Contract) (target : Compile.Target := .prague) where
  code : Compile.Compiled target
  built : Compile.compile c (target := target) = .ok code ∨
    ∃ runtime, Compile.link c runtime (target := target) = .ok code

def Contract.blueprint (c : Contract)
    (target : Compile.Target := .prague) : Except String (Blueprint c target) :=
  match built : Compile.compile c (target := target) with
  | .ok code => .ok ⟨code, .inl built⟩
  | .error reason => .error reason

def Contract.linked (c : Contract) (runtime : ByteArray)
    (target : Compile.Target := .prague) : Except String (Blueprint c target) :=
  match built : Compile.link c runtime (target := target) with
  | .ok code => .ok ⟨code, .inr ⟨runtime, built⟩⟩
  | .error reason => .error reason

namespace Blueprint

variable {V : Ty → Type} {ι : Operand} {c : Contract} {target : Compile.Target}

def initCode (b : Blueprint c target) (args : Args V c.ctorParams) : Expr V .bytes :=
  raw b.code.creation.data.toList ++ abiEncode args

/-- Curried constructor arguments are inferred from the linked contract. -/
def create3 (b : Blueprint c target) (salt : Expr V .u256) :
    Handler V ι (Expr V .address) c.ctorParams :=
  Handler.ofArgs fun args => Omegyu.create3 (b.initCode args) salt

/-- Only a payable constructor accepts an endowment. -/
structure Paying (V : Ty → Type) (c : Contract) (target : Compile.Target := .prague) where
  blueprint : Blueprint c target
  value : Expr V .u256
  payable : c.ctorPayable = true

def paying (b : Blueprint c target) (value : Expr V .u256)
    (allowed : c.ctorPayable = true := by
      derived first
        | decide
        | refuse "This contract's constructor takes no ether. Create the contract without \
            ether, or deploy it with `(ctorPayable := true)`.") : Paying V c target :=
  ⟨b, value, allowed⟩

def Paying.create3 (b : Paying V c target) (salt : Expr V .u256) :
    Handler V ι (Expr V .address) c.ctorParams :=
  Handler.ofArgs fun args => Omegyu.create3 (b.blueprint.initCode args) salt b.value

end Blueprint
end Omegyu
