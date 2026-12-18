import Omegyu.Std.ERC

/-! Machine-readable signatures for the independent OpenZeppelin ABI comparison. -/

open Omegyu Omegyu.Std

def mode : Mutability → String
  | .view => "view"
  | .payable => "payable"
  | .nonpayable => "nonpayable"

def main : IO Unit := do
  for spec in ERC.catalog do
    for sig in spec.methods do
      let mutability := if sig ∈ spec.pureMethods then "pure" else mode sig.mutability
      -- The catalog's only tuple output is the static royaltyInfo pair.
      let outputs := match sig.result with
        | .tuple ts => ts
        | t => [t]
      IO.println s!"{spec.name} function {signature sig.name sig.params} {mutability} ({Ty.abiNames outputs})"
    for sig in spec.flat do
      IO.println s!"{spec.name} function {signature sig.name sig.inputs} {mode sig.mode} ({Ty.abiNames sig.outputs})"
    for e in spec.events do
      let indexed := String.join (e.indexed.map fun flag => if flag then "1" else "0")
      IO.println s!"{spec.name} event {signature e.name e.params} [{indexed}]"
    for e in spec.errors do
      IO.println s!"{spec.name} error {signature e.name e.params}"
