import Omegyu.Std.ERC.Interfaces.Schema

/-! Introspection declarations from OpenZeppelin Contracts 5.7.0. -/

namespace Omegyu.Std

structure IERC165 where
  supportsInterface (interfaceId : Bytes4) : View Bool
  deriving Interface

def IERC165.schema : ERC.Schema where
  name := "IERC165"
  methods := IERC165.interface

structure IERC1271 where
  isValidSignature (hash : Bytes32) (signature : Bytes) : View Bytes4
  deriving Interface

def IERC1271.schema : ERC.Schema where
  name := "IERC1271"
  methods := IERC1271.interface

structure IERC1820Implementer where
  canImplementInterfaceForAddress (interfaceHash : Bytes32) (account : Address) : View Bytes32
  deriving Interface

def IERC1820Implementer.schema : ERC.Schema where
  name := "IERC1820Implementer"
  methods := IERC1820Implementer.interface

structure IERC1820Registry where
  getInterfaceImplementer (account : Address) (_interfaceHash : Bytes32) : View Address
  getManager (account : Address) : View Address
  implementsERC165Interface (account : Address) (interfaceId : Bytes4) : View Bool
  implementsERC165InterfaceNoCache (account : Address) (interfaceId : Bytes4) : View Bool
  interfaceHash (interfaceName : String) : View Bytes32
  setInterfaceImplementer (account : Address) (_interfaceHash : Bytes32)
    (implementer : Address) : Call Unit
  setManager (account : Address) (newManager : Address) : Call Unit
  updateERC165Cache (account : Address) (interfaceId : Bytes4) : Call Unit
  deriving Interface

inductive IERC1820Registry.Event where
  | InterfaceImplementerSet (account : Indexed Address) (interfaceHash : Indexed Bytes32)
    (implementer : Indexed Address)
  | ManagerChanged (account : Indexed Address) (newManager : Indexed Address)
  deriving Events

def IERC1820Registry.schema : ERC.Schema where
  name := "IERC1820Registry"
  methods := IERC1820Registry.interface
  events := Events.decls IERC1820Registry.Event
  pureMethods := [IERC1820Registry.interfaceHash.sig]

structure IERC1822Proxiable where
  proxiableUUID : View Bytes32
  deriving Interface

def IERC1822Proxiable.schema : ERC.Schema where
  name := "IERC1822Proxiable"
  methods := IERC1822Proxiable.interface

inductive IERC1967.Event where
  | AdminChanged (previousAdmin : Address) (newAdmin : Address)
  | BeaconUpgraded (beacon : Indexed Address)
  | Upgraded (implementation : Indexed Address)
  deriving Events

def IERC1967.schema : ERC.Schema where
  name := "IERC1967"
  events := Events.decls IERC1967.Event

def IERC5267.eip712Domain : ERC.FlatFunction where
  name := "eip712Domain"
  inputs := []
  outputs := [.fixed ⟨1, by decide⟩, .string, .string, .u256, .address, .bytes32, .array .u256]
  mode := .view

inductive IERC5267.Event where
  | EIP712DomainChanged
  deriving Events

def IERC5267.schema : ERC.Schema where
  name := "IERC5267"
  events := Events.decls IERC5267.Event
  flat := [IERC5267.eip712Domain]

structure IERC5313 where
  owner : View Address
  deriving Interface

def IERC5313.schema : ERC.Schema where
  name := "IERC5313"
  methods := IERC5313.interface

structure IERC6372 where
  CLOCK_MODE : View String
  clock : View (Val (.uint ⟨48, by decide⟩))
  deriving Interface

def IERC6372.schema : ERC.Schema where
  name := "IERC6372"
  methods := IERC6372.interface

structure IERC5805 where
  «delegate» (delegatee : Address) : Call Unit
  delegateBySig (delegatee : Address) (nonce : U256) (expiry : U256) (v : U8) (r : Bytes32)
    (s : Bytes32) : Call Unit
  delegates (account : Address) : View Address
  getPastTotalSupply (timepoint : U256) : View U256
  getPastVotes (account : Address) (timepoint : U256) : View U256
  getVotes (account : Address) : View U256
  deriving Interface

inductive IERC5805.Event where
  | DelegateChanged (delegator : Indexed Address) (fromDelegate : Indexed Address)
    (toDelegate : Indexed Address)
  | DelegateVotesChanged («delegate» : Indexed Address) (previousVotes : U256) (newVotes : U256)
  deriving Events

inductive IERC5805.Error where
  | VotesExpiredSignature (expiry : U256)
  deriving Errors

def IERC5805.schema : ERC.Schema where
  name := "IERC5805"
  methods := IERC6372.schema.methods ++ IERC5805.interface
  events := Events.decls IERC5805.Event
  errors := Errors.decls IERC5805.Error

inductive IERC7751.Error where
  | WrappedError (target : Address) («selector» : Bytes4) (reason : Bytes) (details : Bytes)
  deriving Errors

def IERC7751.schema : ERC.Schema where
  name := "IERC7751"
  errors := Errors.decls IERC7751.Error

structure IERC7913SignatureVerifier where
  verify (key : Bytes) (hash : Bytes32) (signature : Bytes) : View Bytes4
  deriving Interface

def IERC7913SignatureVerifier.schema : ERC.Schema where
  name := "IERC7913SignatureVerifier"
  methods := IERC7913SignatureVerifier.interface

end Omegyu.Std
