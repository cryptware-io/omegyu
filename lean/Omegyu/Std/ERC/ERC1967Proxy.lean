import Omegyu.Compile.Abi
import Omegyu.Dsl.Packing
import Omegyu.Std.ERC.Interfaces.Introspection

/-!
# An ERC-1967 proxy for UUPS implementations

Use `ERC1967Proxy.compile` or `ERC1967Proxy.artifact`. The bootstrap
constructor atomically sets the implementation and delegates a required
initializer. The forwarding runtime accepts every byte string, even
empty or malformed ABI input, and has no selectors of its own.
-/

namespace Omegyu.Std.ERC1967Proxy

open Dsl

def slot : Nat := 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc

structure Slots where
  implementation : AtSlot slot Address
  deriving Storage

inductive Error where
  | ERC1967InvalidImplementation (implementation : Address)
  | ERC1967NonPayable
  | ERC1967ProxyUninitialized
  | ERC1967ImplementationChanged
  | FailedCall
  deriving Errors

def install : Action [Address, Bytes] Unit := fun target data => do
  require 0 < data.length || callvalue == 0 else Error.revert .ERC1967NonPayable
  let code ← hasCode target
  require code else Error.revert (.ERC1967InvalidImplementation target)
  Slots.store.implementation ≔ target
  IERC1967.Event.emit (.Upgraded target)
  if 0 < data.length then
    let ok ← delegateCall target data
    require ok else Error.revert .FailedCall
    let installed ← Slots.store.implementation.load
    require installed == target else Error.revert .ERC1967ImplementationChanged

def init : Constructor [Address, Bytes] Unit := fun target data => do
  require 0 < data.length else Error.revert .ERC1967ProxyUninitialized
  install target data

def bootstrap : Contract :=
  (Module.ofMethods []).deployed "ERC1967Proxy" init (ctorPayable := true)
    (layout := .use Slots.layout)

/-- Memory above the emitter's frame, checked against its certificate.
Neither the input nor the output is interpreted as ABI values. -/
def buffer : Nat := 32

def runtime : Ir.Code :=
  let p := Ir.Expr.lit (BitVec.ofNat 256 buffer)
  let n := Ir.Expr.env .calldatasize
  let zero := Ir.Expr.lit 0
  .sload 0 .persistent (.lit (BitVec.ofNat 256 slot))
    (.calldatacopy p zero n
      (.call 1 ⟨.delegate, .all⟩ (.var 0) zero p n p zero
        (.branch (.var 1)
          (.returndatasize 2 (.returndatacopy p zero (.var 2) (.ret p (.var 2))))
          .bubble)))

def image : Except String ByteArray := do
  let (code, cert) ← Compile.Emit.emittedChecked runtime 0
  if cert.heapBase > buffer then throw "forwarding buffer intersects the emitter frame"
  Compile.assembled code

def compile : Except String Compile.Compiled := do
  Compile.link bootstrap (← image)

def artifact : Except String Lean.Json := do
  return Compile.renderArtifact bootstrap (← compile) (fallback := true)

end Omegyu.Std.ERC1967Proxy
