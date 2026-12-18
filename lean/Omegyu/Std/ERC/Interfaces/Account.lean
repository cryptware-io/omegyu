import Omegyu.Std.ERC.Interfaces.Schema

/-! Account declarations from OpenZeppelin Contracts 5.7.0. -/

namespace Omegyu.Std

structure PackedUserOperation where
  sender : Address
  nonce : U256
  initCode : Bytes
  callData : Bytes
  accountGasLimits : Bytes32
  preVerificationGas : U256
  gasFees : Bytes32
  paymasterAndData : Bytes
  signature : Bytes
  deriving Value

structure IERC7579AccountConfig where
  accountId : View String
  supportsExecutionMode (encodedMode : Bytes32) : View Bool
  supportsModule (moduleTypeId : U256) : View Bool
  deriving Interface

def IERC7579AccountConfig.schema : ERC.Schema where
  name := "IERC7579AccountConfig"
  methods := IERC7579AccountConfig.interface

structure IERC7579Execution where
  execute (mode : Bytes32) (executionCalldata : Bytes) : Payable Unit
  executeFromExecutor (mode : Bytes32) (executionCalldata : Bytes) : Payable (Array Bytes)
  deriving Interface

def IERC7579Execution.schema : ERC.Schema where
  name := "IERC7579Execution"
  methods := IERC7579Execution.interface

structure IERC7579Module where
  isModuleType (moduleTypeId : U256) : View Bool
  onInstall (data : Bytes) : Call Unit
  onUninstall (data : Bytes) : Call Unit
  deriving Interface

def IERC7579Module.schema : ERC.Schema where
  name := "IERC7579Module"
  methods := IERC7579Module.interface

structure IERC7579Hook where
  postCheck (hookData : Bytes) : Call Unit
  preCheck (msgSender : Address) (value : U256) (msgData : Bytes) : Call Bytes
  deriving Interface

def IERC7579Hook.schema : ERC.Schema where
  name := "IERC7579Hook"
  methods := IERC7579Module.schema.methods ++ IERC7579Hook.interface

structure IERC7579ModuleConfig where
  installModule (moduleTypeId : U256) («module» : Address) (initData : Bytes) : Call Unit
  isModuleInstalled (moduleTypeId : U256) («module» : Address) (additionalContext : Bytes) : View Bool
  uninstallModule (moduleTypeId : U256) («module» : Address) (deInitData : Bytes) : Call Unit
  deriving Interface

inductive IERC7579ModuleConfig.Event where
  | ModuleInstalled (moduleTypeId : U256) («module» : Address)
  | ModuleUninstalled (moduleTypeId : U256) («module» : Address)
  deriving Events

def IERC7579ModuleConfig.schema : ERC.Schema where
  name := "IERC7579ModuleConfig"
  methods := IERC7579ModuleConfig.interface
  events := Events.decls IERC7579ModuleConfig.Event

structure IERC7579Validator where
  isValidSignatureWithSender (sender : Address) (hash : Bytes32) (signature : Bytes) : View Bytes4
  validateUserOp (userOp : PackedUserOperation) (userOpHash : Bytes32) : Call U256
  deriving Interface

def IERC7579Validator.schema : ERC.Schema where
  name := "IERC7579Validator"
  methods := IERC7579Module.schema.methods ++ IERC7579Validator.interface

structure IERC7821 where
  execute (mode : Bytes32) (executionData : Bytes) : Payable Unit
  supportsExecutionMode (mode : Bytes32) : View Bool
  deriving Interface

def IERC7821.schema : ERC.Schema where
  name := "IERC7821"
  methods := IERC7821.interface

end Omegyu.Std
