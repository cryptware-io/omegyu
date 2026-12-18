import Omegyu.Crypto.Keccak
import Omegyu.Lang.Ty

/-!
# Names on the wire

The events and errors of a contract's interface, and the hashes of
signatures that Solidity's ABI identifies methods, events and errors by.
-/

namespace Omegyu

/-- An event: its name, the types of its parameters, which of them are
indexed and their names.  `indexed` and `names` run along the parameters;
those `indexed` does not reach are not indexed, and those `names` does not
reach have no name.  A name is the ABI's JSON's only: nothing hashes it. -/
structure EventDecl where
  name : String
  params : List Ty
  indexed : List Bool := []
  names : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- An error, which a revert carries, with the names of its parameters. -/
structure ErrorDecl where
  name : String
  params : List Ty
  names : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- What a method may do: read only, write, or write and receive ether. -/
inductive Mutability where
  | view
  | nonpayable
  | payable
  deriving DecidableEq, Repr, Inhabited

/-- A method of another contract's interface: what a call names, sends and
expects back.  A call of a view cannot change state, and only a call of a
payable method can carry ether.  `names` names the parameters for the ABI's
JSON only, as an event's do; nothing hashes them. -/
structure Sig where
  name : String
  params : List Ty
  result : Ty := .unit
  mutability : Mutability := .nonpayable
  names : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- Whether the signature is a view's: a call through it is a static call. -/
def Sig.view (sig : Sig) : Bool := sig.mutability = .view

/-- The signatures a contract is called through.  `deriving Interface`
computes one from a Lean structure, which serves the callers and the
implementation (`Omegyu/Dsl/Deriving/Interface.lean`). -/
abbrev Interface := List Sig

namespace Interface

/-- No two signatures share a name and parameter types, by which a call
selects a method. -/
def Distinct (I : Interface) : Prop := (I.map fun sig => (sig.name, sig.params)).Nodup

instance (I : Interface) : Decidable I.Distinct := inferInstanceAs (Decidable (List.Nodup _))

end Interface

/-- The signature Solidity hashes: the name and the parameter types. -/
def signature (name : String) (params : List Ty) : String :=
  s!"{name}({",".intercalate (params.map Ty.abiName)})"

/-- The hash of a signature: an event's first topic. -/
def signatureHash (name : String) (params : List Ty) : U256 :=
  U256.ofBytes (Keccak.hash (signature name params).toUTF8)

/-- The first four bytes of a signature's hash, which select a method or
name an error. -/
def selector (name : String) (params : List Ty) : U256 :=
  signatureHash name params >>> 224

end Omegyu
