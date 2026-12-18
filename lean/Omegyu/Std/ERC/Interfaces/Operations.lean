import Omegyu.Std.ERC.Interfaces.ERC20
import Omegyu.Std.ERC.Interfaces.Introspection

/-! Operations declarations from OpenZeppelin Contracts 5.7.0. -/

namespace Omegyu.Std

structure IERC777 where
  authorizeOperator («operator» : Address) : Call Unit
  balanceOf (owner : Address) : View U256
  burn (amount : U256) (data : Bytes) : Call Unit
  defaultOperators : View (Array Address)
  granularity : View U256
  isOperatorFor («operator» : Address) (tokenHolder : Address) : View Bool
  name : View String
  operatorBurn (account : Address) (amount : U256) (data : Bytes) (operatorData : Bytes) : Call Unit
  operatorSend (sender : Address) (recipient : Address) (amount : U256) (data : Bytes)
    (operatorData : Bytes) : Call Unit
  revokeOperator («operator» : Address) : Call Unit
  send (recipient : Address) (amount : U256) (data : Bytes) : Call Unit
  symbol : View String
  totalSupply : View U256
  deriving Interface

inductive IERC777.Event where
  | AuthorizedOperator («operator» : Indexed Address) (tokenHolder : Indexed Address)
  | Burned («operator» : Indexed Address) («from» : Indexed Address) (amount : U256) (data : Bytes)
    (operatorData : Bytes)
  | Minted («operator» : Indexed Address) («to» : Indexed Address) (amount : U256) (data : Bytes)
    (operatorData : Bytes)
  | RevokedOperator («operator» : Indexed Address) (tokenHolder : Indexed Address)
  | Sent («operator» : Indexed Address) («from» : Indexed Address) («to» : Indexed Address)
    (amount : U256) (data : Bytes) (operatorData : Bytes)
  deriving Events

def IERC777.schema : ERC.Schema where
  name := "IERC777"
  methods := IERC777.interface
  events := Events.decls IERC777.Event

structure IERC777Recipient where
  tokensReceived («operator» : Address) («from» : Address) («to» : Address) (amount : U256)
    (userData : Bytes) (operatorData : Bytes) : Call Unit
  deriving Interface

def IERC777Recipient.schema : ERC.Schema where
  name := "IERC777Recipient"
  methods := IERC777Recipient.interface

structure IERC777Sender where
  tokensToSend («operator» : Address) («from» : Address) («to» : Address) (amount : U256)
    (userData : Bytes) (operatorData : Bytes) : Call Unit
  deriving Interface

def IERC777Sender.schema : ERC.Schema where
  name := "IERC777Sender"
  methods := IERC777Sender.interface

structure IERC1363 where
  approveAndCall (spender : Address) (value : U256) : Call Bool
  transferAndCall («to» : Address) (value : U256) : Call Bool
  transferFromAndCall («from» : Address) («to» : Address) (value : U256) : Call Bool
  deriving Interface

structure IERC1363.WithData where
  approveAndCall (spender : Address) (value : U256) (data : Bytes) : Call Bool
  transferAndCall («to» : Address) (value : U256) (data : Bytes) : Call Bool
  transferFromAndCall («from» : Address) («to» : Address) (value : U256) (data : Bytes) : Call Bool
  deriving Interface

def IERC1363.schema : ERC.Schema where
  name := "IERC1363"
  methods := IERC20.schema.methods ++ IERC165.schema.methods ++ IERC1363.interface ++ IERC1363.WithData.interface
  events := IERC20.schema.events

structure IERC1363Receiver where
  onTransferReceived («operator» : Address) («from» : Address) (value : U256)
    (data : Bytes) : Call Bytes4
  deriving Interface

def IERC1363Receiver.schema : ERC.Schema where
  name := "IERC1363Receiver"
  methods := IERC1363Receiver.interface

structure IERC1363Spender where
  onApprovalReceived (owner : Address) (value : U256) (data : Bytes) : Call Bytes4
  deriving Interface

def IERC1363Spender.schema : ERC.Schema where
  name := "IERC1363Spender"
  methods := IERC1363Spender.interface

structure IERC3156FlashBorrower where
  onFlashLoan (initiator : Address) (token : Address) (amount : U256) (fee : U256)
    (data : Bytes) : Call Bytes32
  deriving Interface

def IERC3156FlashBorrower.schema : ERC.Schema where
  name := "IERC3156FlashBorrower"
  methods := IERC3156FlashBorrower.interface

structure IERC3156FlashLender where
  flashFee (token : Address) (amount : U256) : View U256
  flashLoan (receiver : Address) (token : Address) (amount : U256) (data : Bytes) : Call Bool
  maxFlashLoan (token : Address) : View U256
  deriving Interface

def IERC3156FlashLender.schema : ERC.Schema where
  name := "IERC3156FlashLender"
  methods := IERC3156FlashLender.interface

structure IERC7786GatewaySource where
  sendMessage (recipient : Bytes) (payload : Bytes) (attributes : (Array Bytes)) : Payable Bytes32
  supportsAttribute («selector» : Bytes4) : View Bool
  deriving Interface

inductive IERC7786GatewaySource.Event where
  | MessageSent (sendId : Indexed Bytes32) (sender : Bytes) (recipient : Bytes) (payload : Bytes)
    (value : U256) (attributes : (Array Bytes))
  deriving Events

inductive IERC7786GatewaySource.Error where
  | UnsupportedAttribute («selector» : Bytes4)
  deriving Errors

def IERC7786GatewaySource.schema : ERC.Schema where
  name := "IERC7786GatewaySource"
  methods := IERC7786GatewaySource.interface
  events := Events.decls IERC7786GatewaySource.Event
  errors := Errors.decls IERC7786GatewaySource.Error

structure IERC7786Recipient where
  receiveMessage (receiveId : Bytes32) (sender : Bytes) (payload : Bytes) : Payable Bytes4
  deriving Interface

def IERC7786Recipient.schema : ERC.Schema where
  name := "IERC7786Recipient"
  methods := IERC7786Recipient.interface

structure IERC7802 where
  crosschainBurn (_from : Address) (_amount : U256) : Call Unit
  crosschainMint (_to : Address) (_amount : U256) : Call Unit
  deriving Interface

inductive IERC7802.Event where
  | CrosschainBurn («from» : Indexed Address) (amount : U256) (sender : Indexed Address)
  | CrosschainMint («to» : Indexed Address) (amount : U256) (sender : Indexed Address)
  deriving Events

def IERC7802.schema : ERC.Schema where
  name := "IERC7802"
  methods := IERC165.schema.methods ++ IERC7802.interface
  events := Events.decls IERC7802.Event

end Omegyu.Std
