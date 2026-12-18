import Omegyu.Lang.CallGas
import Omegyu.Lang.State

/-!
# The intermediate representation

The language the compiler optimises: words, named once each, and the
EVM's effects on storage, memory and other accounts, without its stack.
A typed statement of the surface language is lowered to it; code for the
stack is emitted from it.

Expressions are pure: they read the variables and the call's context and
compute.  Everything that reads or changes the machine is a step of
`Code`, which names its result and carries the code that follows.  Code
never falls through: every path ends by halting, by jumping to a join
point or by continuing a loop.  So the code after a step is one term, what
a pass rewrites has no context to preserve but the variables in scope, and
the meaning of code is a function of the machine it starts in
(`Omegyu/Ir/Semantics.lean`).

Variables and join points are numbers, compared and collected by the
passes; scope is lexical.

A procedure is code that several places invoke, each with its arguments
and its own code after the invocation, to which the procedure yields its
results.  It is closed: its body reads its parameters, the call and the
machine, not the variables of the code around its declaration, and jumps
to no join point and continues no loop of it.  It may invoke procedures
declared around its own declaration, so no procedure recurses.
-/

namespace Omegyu.Ir

/-- A variable: a word. -/
abbrev Var := Nat

/-- A join point: code that several paths end by jumping to. -/
abbrev Join := Nat

/-- A procedure: closed code that several places invoke. -/
abbrev Proc := Nat

/-- A fact of the call. -/
inductive Env where
  | address | caller | origin | callvalue | calldatasize | timestamp | number | chainid
  | coinbase | prevrandao | gaslimit | basefee | blobbasefee | gasprice
  /-- The size of the running code; in creation, the creation code with the
  constructor's arguments after it. -/
  | codesize
  /-- Where the constructor's arguments start in the running code. -/
  | codeEnd
  deriving DecidableEq, Repr, Inhabited

/-- An immutable input of the frame indexed by a word. -/
inductive Input where
  | calldata | blockHash | blobHash
  deriving DecidableEq, Repr, Inhabited

/-- A pure instruction of one operand. -/
inductive Op1 where
  | iszero | not
  deriving DecidableEq, Repr, Inhabited

/-- A pure instruction of two operands, the first the one the EVM takes
from the top of its stack: `sub x y` is `x - y`, `shl s x` is `x` shifted
by `s`.  The second row reads its operands in two's complement. -/
inductive Op2 where
  | add | sub | mul | div | mod | exp
  | sdiv | smod | slt | sgt | sar | signextend
  | lt | gt | eq
  | and | or | xor | shl | shr | byte
  deriving DecidableEq, Repr, Inhabited

/-- A pure instruction of three operands. -/
inductive Op3 where
  | addmod | mulmod
  deriving DecidableEq, Repr, Inhabited

/-- Only an ordinary CALL takes an explicit payment. A delegate runs
another account's code in this frame's account and inherits its caller. -/
inductive CallKind where
  | ordinary | static | delegate
  deriving DecidableEq, Repr, Inhabited

def CallKind.noTransfer : CallKind → Bool
  | .ordinary => false
  | .static | .delegate => true

def CallKind.ofView (view : Bool) : CallKind :=
  if view then .static else .ordinary

/-- The calling convention and gas operand travel together through the
optimizer, interpreter and emitter. -/
structure CallSpec where
  kind : CallKind
  gas : CallGas
  deriving DecidableEq, Repr, Inhabited

/-- The reference budget only includes a stipend for a payment. -/
def CallSpec.budget (spec : CallSpec) (value : U256) : Option Nat :=
  spec.gas.budget (if spec.kind.noTransfer then 0 else value)

/-- A pure expression. -/
inductive Expr where
  | lit (w : U256)
  | var (v : Var)
  | env (e : Env)
  | input (source : Input) (index : Expr)
  | un (op : Op1) (x : Expr)
  | bin (op : Op2) (x y : Expr)
  | tern (op : Op3) (x y z : Expr)
  deriving DecidableEq, Repr, Inhabited

/-- The capacity checked on a failure path. A known minimum can already
exceed a machine word, so it stays a natural number. -/
inductive Bound where
  | allocation
  | encoding
  | minimum (bytes : Nat)
  | length
  deriving DecidableEq, Repr, Inhabited

/-- Code: steps, each with what follows it, down to an end on every path. -/
inductive Code where
  | let_ (v : Var) (e : Expr) (rest : Code)
  | sload (v : Var) (region : Region) (key : Expr) (rest : Code)
  | sstore (region : Region) (key value : Expr) (rest : Code)
  | mload (v : Var) (offset : Expr) (rest : Code)
  | mstore (offset value : Expr) (rest : Code)
  | mstore8 (offset value : Expr) (rest : Code)
  /-- Copies memory to memory, as `MCOPY`. -/
  | mcopy (target source size : Expr) (rest : Code)
  | calldatacopy (target source size : Expr) (rest : Code)
  | codecopy (target source size : Expr) (rest : Code)
  /-- Copies what the last call returned; fails beyond its end. -/
  | returndatacopy (target source size : Expr) (rest : Code)
  | returndatasize (v : Var) (rest : Code)
  /-- Names fresh memory of a size, rounded up to words, that no earlier
  allocation holds. -/
  | alloc (v : Var) (size : Expr) (rest : Code)
  | keccak (v : Var) (offset size : Expr) (rest : Code)
  | log (topics : List Expr) (offset size : Expr) (rest : Code)
  /-- Calls an account with memory as input and names whether it
  succeeded.  What it returned, as far as `outSize` bytes, is copied to
  memory at `out`; all of it is read with `returndatacopy`. -/
  | call (ok : Var) (spec : CallSpec) (target value offset size out outSize : Expr) (rest : Code)
  /-- CREATE or CREATE2. A salt of zero still selects CREATE2.
  Binds the address word, zero on failure. -/
  | create (v : Var) (value offset size : Expr) (salt : Option Expr) (rest : Code)
  | extcodesize (v : Var) (account : Expr) (rest : Code)
  | balance (v : Var) (account : Expr) (rest : Code)
  /-- Runs the first code when the word is not zero, else the second. -/
  | branch (condition : Expr) (nonzero zero : Code)
  /-- Declares a join point for the scope: jumping to it runs the body
  with its parameters bound, in the variables of the declaration. -/
  | join (j : Join) (params : List Var) (body scope : Code)
  | jump (j : Join) (args : List Expr)
  /-- Runs the body for each index below a count, threading the state:
  the body ends a turn with `continue_`, and `after` runs on the last
  state. -/
  | loop (count : Expr) (index : Var) (state : List Var) (init : List Expr) (body after : Code)
  | continue_ (state : List Expr)
  /-- Declares a procedure for the scope: invoking it runs the body with
  its parameters bound and no other variable. -/
  | proc (p : Proc) (params : List Var) (body scope : Code)
  /-- Runs a procedure on arguments, then the code after it with the
  results it yields bound. -/
  | invoke (p : Proc) (args : List Expr) (results : List Var) (rest : Code)
  /-- Ends a procedure's body: its results go to the code after the
  invocation. -/
  | yield (results : List Expr)
  | stop
  | ret (offset size : Expr)
  | revert (offset size : Expr)
  /-- Reverts with Solidity's `Panic(code)`. -/
  | panic (code : Nat)
  /-- Lowering's capacity failure. The operands record the request for
  the refinement proof. Only the panic payload goes on the wire. -/
  | limit (bound : Bound) (position amount : Expr)
  /-- Reverts with what the last call returned. -/
  | bubble
  /-- Ends a constructor: the runtime code is deployed. -/
  | deploy
  deriving Repr, Inhabited

end Omegyu.Ir
