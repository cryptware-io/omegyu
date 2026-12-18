import Omegyu.Std.ERC.Interfaces.Introspection

/-! NFT declarations from OpenZeppelin Contracts 5.7.0. -/

namespace Omegyu.Std

structure IERC721 where
  approve («to» : Address) (tokenId : U256) : Call Unit
  balanceOf (owner : Address) : View U256
  getApproved (tokenId : U256) : View Address
  isApprovedForAll (owner : Address) («operator» : Address) : View Bool
  ownerOf (tokenId : U256) : View Address
  safeTransferFrom («from» : Address) («to» : Address) (tokenId : U256) : Call Unit
  setApprovalForAll («operator» : Address) (approved : Bool) : Call Unit
  transferFrom («from» : Address) («to» : Address) (tokenId : U256) : Call Unit
  deriving Interface

structure IERC721.WithData where
  safeTransferFrom («from» : Address) («to» : Address) (tokenId : U256) (data : Bytes) : Call Unit
  deriving Interface

inductive IERC721.Event where
  | Approval (owner : Indexed Address) (approved : Indexed Address) (tokenId : Indexed U256)
  | ApprovalForAll (owner : Indexed Address) («operator» : Indexed Address) (approved : Bool)
  | Transfer («from» : Indexed Address) («to» : Indexed Address) (tokenId : Indexed U256)
  deriving Events

def IERC721.schema : ERC.Schema where
  name := "IERC721"
  methods := IERC165.schema.methods ++ IERC721.interface ++ IERC721.WithData.interface
  events := Events.decls IERC721.Event

structure IERC721Enumerable where
  tokenByIndex (index : U256) : View U256
  tokenOfOwnerByIndex (owner : Address) (index : U256) : View U256
  totalSupply : View U256
  deriving Interface

def IERC721Enumerable.schema : ERC.Schema where
  name := "IERC721Enumerable"
  methods := IERC721.schema.methods ++ IERC721Enumerable.interface
  events := IERC721.schema.events

structure IERC721Metadata where
  name : View String
  symbol : View String
  tokenURI (tokenId : U256) : View String
  deriving Interface

def IERC721Metadata.schema : ERC.Schema where
  name := "IERC721Metadata"
  methods := IERC721.schema.methods ++ IERC721Metadata.interface
  events := IERC721.schema.events

structure IERC721Receiver where
  onERC721Received («operator» : Address) («from» : Address) (tokenId : U256)
    (data : Bytes) : Call Bytes4
  deriving Interface

def IERC721Receiver.schema : ERC.Schema where
  name := "IERC721Receiver"
  methods := IERC721Receiver.interface

inductive IERC721Errors.Error where
  | ERC721IncorrectOwner (sender : Address) (tokenId : U256) (owner : Address)
  | ERC721InsufficientApproval («operator» : Address) (tokenId : U256)
  | ERC721InvalidApprover (approver : Address)
  | ERC721InvalidOperator («operator» : Address)
  | ERC721InvalidOwner (owner : Address)
  | ERC721InvalidReceiver (receiver : Address)
  | ERC721InvalidSender (sender : Address)
  | ERC721NonexistentToken (tokenId : U256)
  deriving Errors

def IERC721Errors.schema : ERC.Schema where
  name := "IERC721Errors"
  errors := Errors.decls IERC721Errors.Error

inductive IERC2309.Event where
  | ConsecutiveTransfer (fromTokenId : Indexed U256) (toTokenId : U256)
    (fromAddress : Indexed Address) (toAddress : Indexed Address)
  deriving Events

def IERC2309.schema : ERC.Schema where
  name := "IERC2309"
  events := Events.decls IERC2309.Event

structure IERC2981 where
  royaltyInfo (tokenId : U256) (salePrice : U256) : View (Address × U256)
  deriving Interface

def IERC2981.schema : ERC.Schema where
  name := "IERC2981"
  methods := IERC165.schema.methods ++ IERC2981.interface

inductive IERC4906.Event where
  | BatchMetadataUpdate (_fromTokenId : U256) (_toTokenId : U256)
  | MetadataUpdate (_tokenId : U256)
  deriving Events

def IERC4906.schema : ERC.Schema where
  name := "IERC4906"
  methods := IERC721.schema.methods
  events := IERC721.schema.events ++ Events.decls IERC4906.Event

end Omegyu.Std
