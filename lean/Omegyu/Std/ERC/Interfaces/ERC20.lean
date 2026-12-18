import Omegyu.Std.ERC.Interfaces.Schema

/-! ERC20 declarations from OpenZeppelin Contracts 5.7.0. -/

namespace Omegyu.Std

structure IERC20 where
  totalSupply : View U256
  balanceOf (account : Address) : View U256
  allowance (owner : Address) (spender : Address) : View U256
  transfer («to» : Address) (value : U256) : Call Bool
  approve (spender : Address) (value : U256) : Call Bool
  /-- Moves tokens of `from` using the caller’s allowance. -/
  transferFrom («from» : Address) («to» : Address) (value : U256) : Call Bool
  deriving Interface

inductive ERC20.Event where
  | Approval (owner : Indexed Address) (spender : Indexed Address) (value : U256)
  | Transfer («from» : Indexed Address) («to» : Indexed Address) (value : U256)
  deriving Events

def IERC20.schema : ERC.Schema where
  name := "IERC20"
  methods := IERC20.interface
  events := Events.decls ERC20.Event

inductive ERC20.Error where
  | ERC20InsufficientAllowance (spender : Address) (allowance : U256) (needed : U256)
  | ERC20InsufficientBalance (sender : Address) (balance : U256) (needed : U256)
  | ERC20InvalidApprover (approver : Address)
  | ERC20InvalidReceiver (receiver : Address)
  | ERC20InvalidSender (sender : Address)
  | ERC20InvalidSpender (spender : Address)
  deriving Errors

def IERC20Errors.schema : ERC.Schema where
  name := "IERC20Errors"
  errors := Errors.decls ERC20.Error

structure IERC20Metadata where
  name : View String
  symbol : View String
  decimals : View U8
  deriving Interface

def IERC20Metadata.schema : ERC.Schema where
  name := "IERC20Metadata"
  methods := IERC20.schema.methods ++ IERC20Metadata.interface
  events := IERC20.schema.events

structure IERC20Permit where
  DOMAIN_SEPARATOR : View Bytes32
  nonces (owner : Address) : View U256
  permit (owner : Address) (spender : Address) (value : U256) (deadline : U256) (v : U8)
    (r : Bytes32) (s : Bytes32) : Call Unit
  deriving Interface

def IERC20Permit.schema : ERC.Schema where
  name := "IERC20Permit"
  methods := IERC20Permit.interface

def IERC2612.schema : ERC.Schema where
  name := "IERC2612"
  methods := IERC20Permit.schema.methods

structure IERC3009 where
  authorizationState (authorizer : Address) (nonce : Bytes32) : View Bool
  receiveWithAuthorization («from» : Address) («to» : Address) (value : U256) (validAfter : U256)
    (validBefore : U256) (nonce : Bytes32) (v : U8) (r : Bytes32) (s : Bytes32) : Call Unit
  transferWithAuthorization («from» : Address) («to» : Address) (value : U256) (validAfter : U256)
    (validBefore : U256) (nonce : Bytes32) (v : U8) (r : Bytes32) (s : Bytes32) : Call Unit
  deriving Interface

inductive IERC3009.Event where
  | AuthorizationUsed (authorizer : Indexed Address) (nonce : Indexed Bytes32)
  deriving Events

def IERC3009.schema : ERC.Schema where
  name := "IERC3009"
  methods := IERC3009.interface
  events := Events.decls IERC3009.Event

structure IERC3009Cancel where
  cancelAuthorization (authorizer : Address) (nonce : Bytes32) (v : U8) (r : Bytes32)
    (s : Bytes32) : Call Unit
  deriving Interface

inductive IERC3009Cancel.Event where
  | AuthorizationCanceled (authorizer : Indexed Address) (nonce : Indexed Bytes32)
  deriving Events

def IERC3009Cancel.schema : ERC.Schema where
  name := "IERC3009Cancel"
  methods := IERC3009Cancel.interface
  events := Events.decls IERC3009Cancel.Event

structure IERC7674 where
  temporaryApprove (spender : Address) (value : U256) : Call Bool
  deriving Interface

def IERC7674.schema : ERC.Schema where
  name := "IERC7674"
  methods := IERC20.schema.methods ++ IERC7674.interface
  events := IERC20.schema.events

structure IERC4626 where
  asset : View Address
  convertToAssets (shares : U256) : View U256
  convertToShares (assets : U256) : View U256
  deposit (assets : U256) (receiver : Address) : Call U256
  maxDeposit (receiver : Address) : View U256
  maxMint (receiver : Address) : View U256
  maxRedeem (owner : Address) : View U256
  maxWithdraw (owner : Address) : View U256
  mint (shares : U256) (receiver : Address) : Call U256
  previewDeposit (assets : U256) : View U256
  previewMint (shares : U256) : View U256
  previewRedeem (shares : U256) : View U256
  previewWithdraw (assets : U256) : View U256
  redeem (shares : U256) (receiver : Address) (owner : Address) : Call U256
  totalAssets : View U256
  withdraw (assets : U256) (receiver : Address) (owner : Address) : Call U256
  deriving Interface

inductive IERC4626.Event where
  | Deposit (sender : Indexed Address) (owner : Indexed Address) (assets : U256) (shares : U256)
  | Withdraw (sender : Indexed Address) (receiver : Indexed Address) (owner : Indexed Address)
    (assets : U256) (shares : U256)
  deriving Events

def IERC4626.schema : ERC.Schema where
  name := "IERC4626"
  methods := IERC20Metadata.schema.methods ++ IERC4626.interface
  events := IERC20Metadata.schema.events ++ Events.decls IERC4626.Event

end Omegyu.Std
