import Omegyu.Std.ERC.Interfaces.Introspection

/-! MultiToken declarations from OpenZeppelin Contracts 5.7.0. -/

namespace Omegyu.Std

structure IERC1155 where
  balanceOf (account : Address) (id : U256) : View U256
  balanceOfBatch (accounts : (Array Address)) (ids : (Array U256)) : View (Array U256)
  isApprovedForAll (account : Address) («operator» : Address) : View Bool
  safeBatchTransferFrom («from» : Address) («to» : Address) (ids : (Array U256)) (values :
    (Array U256)) (data : Bytes) : Call Unit
  safeTransferFrom («from» : Address) («to» : Address) (id : U256) (value : U256)
    (data : Bytes) : Call Unit
  setApprovalForAll («operator» : Address) (approved : Bool) : Call Unit
  deriving Interface

inductive IERC1155.Event where
  | ApprovalForAll (account : Indexed Address) («operator» : Indexed Address) (approved : Bool)
  | TransferBatch («operator» : Indexed Address) («from» : Indexed Address)
    («to» : Indexed Address) (ids : (Array U256)) (values : (Array U256))
  | TransferSingle («operator» : Indexed Address) («from» : Indexed Address)
    («to» : Indexed Address) (id : U256) (value : U256)
  | URI (value : String) (id : Indexed U256)
  deriving Events

def IERC1155.schema : ERC.Schema where
  name := "IERC1155"
  methods := IERC165.schema.methods ++ IERC1155.interface
  events := Events.decls IERC1155.Event

structure IERC1155MetadataURI where
  uri (id : U256) : View String
  deriving Interface

def IERC1155MetadataURI.schema : ERC.Schema where
  name := "IERC1155MetadataURI"
  methods := IERC1155.schema.methods ++ IERC1155MetadataURI.interface
  events := IERC1155.schema.events

structure IERC1155Receiver where
  onERC1155BatchReceived («operator» : Address) («from» : Address) (ids : (Array U256)) (values :
    (Array U256)) (data : Bytes) : Call Bytes4
  onERC1155Received («operator» : Address) («from» : Address) (id : U256) (value : U256)
    (data : Bytes) : Call Bytes4
  deriving Interface

def IERC1155Receiver.schema : ERC.Schema where
  name := "IERC1155Receiver"
  methods := IERC165.schema.methods ++ IERC1155Receiver.interface

inductive IERC1155Errors.Error where
  | ERC1155InsufficientBalance (sender : Address) (balance : U256) (needed : U256) (tokenId : U256)
  | ERC1155InvalidApprover (approver : Address)
  | ERC1155InvalidArrayLength (idsLength : U256) (valuesLength : U256)
  | ERC1155InvalidOperator («operator» : Address)
  | ERC1155InvalidReceiver (receiver : Address)
  | ERC1155InvalidSender (sender : Address)
  | ERC1155MissingApprovalForAll («operator» : Address) (owner : Address)
  deriving Errors

def IERC1155Errors.schema : ERC.Schema where
  name := "IERC1155Errors"
  errors := Errors.decls IERC1155Errors.Error

structure IERC6909 where
  allowance (owner : Address) (spender : Address) (id : U256) : View U256
  approve (spender : Address) (id : U256) (amount : U256) : Call Bool
  balanceOf (owner : Address) (id : U256) : View U256
  isOperator (owner : Address) (spender : Address) : View Bool
  setOperator (spender : Address) (approved : Bool) : Call Bool
  transfer (receiver : Address) (id : U256) (amount : U256) : Call Bool
  transferFrom (sender : Address) (receiver : Address) (id : U256) (amount : U256) : Call Bool
  deriving Interface

inductive IERC6909.Event where
  | Approval (owner : Indexed Address) (spender : Indexed Address) (id : Indexed U256) (amount : U256)
  | OperatorSet (owner : Indexed Address) (spender : Indexed Address) (approved : Bool)
  | Transfer (caller : Address) (sender : Indexed Address) (receiver : Indexed Address)
    (id : Indexed U256) (amount : U256)
  deriving Events

def IERC6909.schema : ERC.Schema where
  name := "IERC6909"
  methods := IERC165.schema.methods ++ IERC6909.interface
  events := Events.decls IERC6909.Event

structure IERC6909ContentURI where
  contractURI : View String
  tokenURI (id : U256) : View String
  deriving Interface

def IERC6909ContentURI.schema : ERC.Schema where
  name := "IERC6909ContentURI"
  methods := IERC6909.schema.methods ++ IERC6909ContentURI.interface
  events := IERC6909.schema.events

structure IERC6909Metadata where
  decimals (id : U256) : View U8
  name (id : U256) : View String
  symbol (id : U256) : View String
  deriving Interface

def IERC6909Metadata.schema : ERC.Schema where
  name := "IERC6909Metadata"
  methods := IERC6909.schema.methods ++ IERC6909Metadata.interface
  events := IERC6909.schema.events

structure IERC6909TokenSupply where
  totalSupply (id : U256) : View U256
  deriving Interface

def IERC6909TokenSupply.schema : ERC.Schema where
  name := "IERC6909TokenSupply"
  methods := IERC6909.schema.methods ++ IERC6909TokenSupply.interface
  events := IERC6909.schema.events

end Omegyu.Std
