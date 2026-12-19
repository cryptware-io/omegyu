import Lean.Data.Json
import Omegyu.Compile.Resources.Certify
import Omegyu.Compile.StorageLayout
import Omegyu.Data.Hex
import Omegyu.Lang.Inventory

/-!
# What a compiled contract is given out as

The contract's ABI in Solidity's JSON, and an artifact with the ABI, the
code and the layout.  The events and errors of the ABI are the contract's
inventory, so they are the ones its code emits and reverts with.  An
event's or an error's parameters have the names of the fields of its
constructor; a method's those of its interface's field, and none for a
method built without one.
-/

namespace Omegyu.Compile

open Lean (Json toJson)

/-- The type Solidity would declare for a sum, by its name: an `enum` when
no alternative has words, else a `struct`, within arrays as they are.
Nothing for other types, for a sum without a name and for an enum of more
than 256, which Solidity has not. -/
def internalType : Ty → Option String
  | .sum τs _ l =>
    if l.isEmpty then none
    else if Values.size τs = 0 then if τs.length ≤ 256 then some ("enum " ++ l) else none
    else some ("struct " ++ l)
  | .array a => (internalType a).map (· ++ "[]")
  | .vector a n _ => (internalType a).map (· ++ s!"[{n}]")
  | _ => none

/-- The fields describing a value of a type named `name` in the ABI, with
its components if it has any, and its `internalType` if it is a sum. -/
private def described (name : String) (d : String × List Json) (internal : Option String)
    (indexed : Option Bool := none) : Json :=
  Json.mkObj <| [("name", .str name), ("type", .str d.1)]
    ++ (if d.2.isEmpty then [] else [("components", .arr d.2.toArray)])
    ++ Json.opt "internalType" internal ++ Json.opt "indexed" indexed

private def limbs (n : Nat) : List Json :=
  List.replicate n (json% { name: "", type: "uint256" })

mutual
/-- A type's name in the ABI and, for tuples, their components.  An array
of tuples is a `tuple[]` with the tuple's components, a struct's members
have their names, a wide integer is a tuple of `uint256`s, and a sum its
tag (`Ty.tagName`) or the tuple of its tag and its alternatives with
words. -/
def describe : Ty → String × List Json
  | .tuple τs ns => ("tuple", describeAll τs ns none)
  | .array a =>
    let (name, components) := describe a
    (name ++ "[]", components)
  | .vector a n _ =>
    let (name, components) := describe a
    (name ++ s!"[{n}]", components)
  | .wide k => ("tuple", limbs (k + 2))
  | .sum τs ns _ =>
    let tag : String × List Json :=
      if Ty.tagWords τs.length = 1 then (Ty.tagName τs.length, [])
      else ("tuple", limbs (Ty.tagWords τs.length))
    if Values.size τs = 0 then tag
    else ("tuple", described "tag" tag none :: describeAlts τs ns)
  | τ => (τ.abiName, [])
/-- Consume types, optional names and event flags together in declaration order. -/
def describeAll : List Ty → List String → Option (List Bool) → List Json
  | [], _, _ => []
  | τ :: τs, ns, flags =>
    described (ns.headD "") (describe τ) (internalType τ) (flags.map (·.headD false)) ::
      describeAll τs ns.tail (flags.map List.tail)
/-- The components of a sum's alternatives that have words, with their names. -/
def describeAlts : List Ty → List String → List Json
  | [], _ => []
  | τ :: τs, ns =>
    let rest := describeAlts τs ns.tail
    if τ.size = 0 then rest
    else described (ns.headD "") (describe τ) (internalType τ) :: rest
end

private def params (τs : List Ty) (names : List String := [])
    (indexed : Option (List Bool) := none) : Json :=
  .arr (describeAll τs names indexed).toArray

def mutability : Mutability → String
  | .view => "view"
  | .nonpayable => "nonpayable"
  | .payable => "payable"

def methodAbi {ι : Operand} (m : Method ι) : Json :=
  json% {
    type: "function", name: $(m.name), inputs: $(params m.params m.names),
    outputs: $(if m.result.size = 0 then Json.arr #[] else params [m.result]),
    stateMutability: $(mutability m.mutability)
  }

def eventAbi (e : EventDecl) : Json :=
  let inputs := params e.params e.names (some e.indexed)
  json% { type: "event", name: $(e.name), inputs: $inputs, anonymous: false }

def errorAbi (e : ErrorDecl) : Json :=
  json% { type: "error", name: $(e.name), inputs: $(params e.params e.names) }

/-- The ABI lists the constructor, entry points, events and errors in declaration order. -/
def abi (c : Contract) (fallback : Bool := false) : Json :=
  let ctor := json% {
    type: "constructor", inputs: $(params c.ctorParams),
    stateMutability: $(if c.ctorPayable then "payable" else "nonpayable")
  }
  toJson <| [ctor] ++ c.methods.map methodAbi
    ++ (if c.receive.isSome then [json% { type: "receive", stateMutability: "payable" }] else [])
    ++ (if fallback then [json% { type: "fallback", stateMutability: "payable" }] else [])
    ++ c.events.map eventAbi ++ c.errors.map errorAbi

/-- Resource quantities are decimal strings so JSON clients can read them exactly. -/
private def costJson (estimate : Option Evm.Gas.Estimate)
    (reply : Option Evm.Gas.ReplyCost) : Json :=
  match estimate with
  | none => json% { scope: "transaction" }
  | some a =>
    let budget := callBudget a
    let (kind, gas) := match budget.gas with
      | .total n => ("total", n)
      | .plusCalls n => ("plusCalls", n)
    let byReply := reply.bind fun p =>
      if a.invokes && (p.eval 0).localGas < a.localGas then
        some (json% {
          fixed: $(toString p.fixed), rate: $(toString p.rate),
          memory: $(toString p.memory), offset: $(toString p.offset)
        })
      else none
    Json.mkObj <| [("scope", .str "uniform"), ("gas", .str (toString gas)),
      ("kind", .str kind), ("stackWords", .str (toString budget.stack)),
      ("memoryWords", .str (toString budget.memory)),
      ("aboveBlockLimit", .bool (decide (gas > Evm.Fork.prague.fees.maxBlockGas)))]
      ++ Json.opt "byReply" byReply

def Certificate.json {c : Contract} {p : Compiled} {fuel : Nat}
    (report : Certificate c p .prague fuel) : Json :=
  let creation := costJson (report.constructorCost.map (Deployment.cost c p))
    (report.constructorByReply.map fun r => { r with fixed := r.fixed + Deployment.deposit c p })
  let routes := report.entries.map fun e =>
    json% { route: $(Inspector.routeName e.route), bound: $(costJson e.estimate e.byReply) }
  json% { fork: "prague", analysisDepth: $fuel, creation: $creation, routes: $routes }

/-- Each target supplies the analysis for its own resource schedule. -/
class ResourceOutput (target : Target) where
  describe : Contract → Compiled target → Json

instance : ResourceOutput .prague where
  describe c p := (certificate c p .prague 4096).json

/-- Before construction the immutable words in a runtime template are all zero. -/
def Compiled.template {target : Target} (compiled : Compiled target) (result : Ty) : ByteArray :=
  compiled.runtime ++ ByteArray.mk (Array.replicate (32 * result.size) 0)

/-- A wildcard in the inventory denotes arbitrary calldata. The immutable
layout describes the suffix that the constructor replaces at deployment. -/
private def render {target : Target} (c : Contract) (compiled : Compiled target)
    (fallback : Bool) (resources : Json) : Json :=
  let (persistent, transient) := StorageLayout.layouts c
  let size := 32 * c.ctorResult.size
  let suffix := if size = 0 then none else
    some (json% {
      offset: $(compiled.runtime.size), length: $size, result: $(described "" (describe c.ctorResult) (internalType c.ctorResult))
    })
  let calls := c.calls.map fun
    | .method sig => signature sig.name sig.params
    | .raw => "*"
    | .staticCall => "STATICCALL *"
    | .delegate => "DELEGATECALL *"
    | .create => "CREATE"
    | .create2 => "CREATE2"
  Json.mkObj <| [
    ("contractName", .str c.name), ("abi", abi c fallback),
    ("bytecode", .str ("0x" ++ Hex.encode compiled.creation)),
    ("deployedBytecode", .str ("0x" ++ Hex.encode (compiled.template c.ctorResult))),
    ("resources", resources), ("storageLayout", persistent), ("transientStorageLayout", transient),
    ("calls", toJson calls), ("sendsEther", .bool c.pays)
  ] ++ Json.opt "immutableLayout" suffix

/-- Render a linked image, including hand-written dispatchers. -/
def renderArtifact {target : Target} [ResourceOutput target] (c : Contract)
    (compiled : Compiled target) (fallback : Bool := false) : Json :=
  render c compiled fallback (ResourceOutput.describe c compiled)

def Build.artifact {c : Contract} {fuel : Nat} {share : Bool}
    (image : Build c .prague fuel share) : Json :=
  render c image.program false image.toCertificate.json

def artifact (c : Contract) (target : Target := .prague) [ResourceOutput target] :
    Except String Json := do
  let image ← Compilation.create c true target
  return renderArtifact c image.program

end Omegyu.Compile
