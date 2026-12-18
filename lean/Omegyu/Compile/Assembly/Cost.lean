import Omegyu.Evm.Prague.Fork

/-!
# What instructions do to the stack and cost

The words each instruction takes from the stack and leaves on it, its
static gas, which instructions are pure operations on words, and the
prices that the assembly passes weigh: bytes of code against gas, by the
selected fork's deposit and fixed charges over 200 runs.  The gas of a path that can only revert
does not count.

The instructions inside a block are items: operations, and pushes of the
end of the code, words the passes do not know but may move, copy or drop
like any other push.
-/

namespace Omegyu.Compile.Assembly

open Omegyu.Evm (Op)

instance : Hashable Op where
  hash
    | .push n v => mixHash (hash n.val) (hash v)
    | o => hash o.opcode

/-- The words an instruction takes from the stack and the words it leaves. -/
def stackEffect : Op → Nat × Nat
  | .stop | .jumpdest | .invalid => (0, 0)
  | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .exp | .signextend | .lt | .gt
  | .slt | .sgt | .eq | .and | .or | .xor | .byte | .shl | .shr | .sar | .keccak256 => (2, 1)
  | .addmod | .mulmod => (3, 1)
  | .iszero | .not | .balance | .calldataload | .extcodesize | .extcodehash | .blockhash
  | .mload | .sload | .tload | .blobhash => (1, 1)
  | .address | .origin | .caller | .callvalue | .calldatasize | .codesize | .gasprice
  | .returndatasize | .coinbase | .timestamp | .number | .prevrandao | .gaslimit
  | .chainid | .selfbalance | .basefee | .blobbasefee | .pc | .msize | .gas
  | .push _ _ => (0, 1)
  | .calldatacopy | .codecopy | .returndatacopy | .mcopy => (3, 0)
  | .extcodecopy => (4, 0)
  | .pop | .jump | .selfdestruct => (1, 0)
  | .mstore | .mstore8 | .sstore | .tstore | .jumpi | .return | .revert => (2, 0)
  | .dup n => (n.val + 1, n.val + 2)
  | .swap n => (n.val + 2, n.val + 2)
  | .log n => (n.val + 2, 0)
  | .create => (3, 1)
  | .create2 => (4, 1)
  | .call | .callcode => (7, 1)
  | .delegatecall | .staticcall => (6, 1)

/-- Whether an instruction has no effect but its result: a pure operation on
words.  Reads of memory, storage and the environment are not. -/
def isPure : Op → Bool
  | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .addmod | .mulmod | .exp
  | .signextend | .lt | .gt | .slt | .sgt | .eq | .iszero | .and | .or | .xor | .not
  | .byte | .shl | .shr | .sar => true
  | _ => false

/-- Whether an instruction ends the code's run. -/
def halting : Op → Bool
  | .stop | .return | .revert | .invalid | .selfdestruct => true
  | _ => false

/-- The result of a pure operation on operands, the top first, as the
interpreter computes it. -/
def evaluate (o : Op) (operands : List U256) : Option U256 :=
  if !isPure o then none
  else
    let frame : Evm.Frame :=
      { msg := { self := 0, code := o.encode, caller := 0, origin := 0 }
        block := {}, jumpdests := #[], world := {}, stack := operands }
    match Evm.step frame with
    | .next f => match f.stack with
      | [r] => some r
      | _ => none
    | _ => none

/-- Bytes of code and static gas, or a change in them. -/
structure Cost where
  bytes : Int := 0
  gas : Int := 0
  deriving Repr, BEq, Inhabited

instance : Add Cost := ⟨fun a b => ⟨a.bytes + b.bytes, a.gas + b.gas⟩⟩

/-- The bytes and static gas of an instruction. -/
def opCost (fork : Evm.Fork) (o : Op) : Cost := ⟨o.size, fork.isa.base o⟩

/-- The bytes and static gas of instructions in sequence. -/
def opsCost (fork : Evm.Fork) (ops : List Op) : Cost := ops.foldl (fun c o => c + opCost fork o) {}

/-- An instruction inside a block: an operation, or a push of the end of
the code plus `extra`, a word known once the code is laid out. -/
inductive Item where
  | op (o : Op)
  | pushEnd (extra : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Item

/-- The operation an item is, if it is one. -/
def op? : Item → Option Op
  | op o => some o
  | pushEnd _ => none

/-- The words an item takes from the stack and the words it leaves. -/
def effect : Item → Nat × Nat
  | op o => stackEffect o
  | pushEnd _ => (0, 1)

/-- Price a push of the end as a two-byte operand until layout resolves it. -/
def estimate : Item → Op
  | op o => o
  | pushEnd _ => .push 2 0

/-- The value an item pushes, if it is a literal. -/
def literal? : Item → Option U256
  | op (.push _ v) => some v
  | _ => none

/-- Whether an item pushes a word and does nothing else. -/
def isPush : Item → Bool
  | op (.push _ _) | pushEnd _ => true
  | _ => false

/-- Whether removing an item changes nothing but the stack: a push, a
`DUP`, a `SWAP`, a `POP` or a pure operation. -/
def effectFree : Item → Bool
  | op (.dup _) | op (.swap _) | op .pop | op (.push _ _) | pushEnd _ => true
  | op o => isPure o

end Item

/-- The bytes and static gas of items in sequence. -/
def itemsCost (fork : Evm.Fork) (items : List Item) : Cost :=
  items.foldl (fun c i => c + opCost fork i.estimate) {}

/-- The bytes of items in sequence. -/
def itemsBytes (items : Array Item) : Nat := items.foldl (fun n i => n + i.estimate.size) 0

/-- Whether the gas of code counts: not on a path that can only revert. -/
inductive Weight where
  | counted
  | uncounted
  deriving DecidableEq, Repr, Inhabited

/-- A cost weighed by the objective, with its bytes, which break ties. -/
structure Price where
  value : Int
  size : Int
  deriving Repr, BEq, Inhabited

instance : Add Price := ⟨fun a b => ⟨a.value + b.value, a.size + b.size⟩⟩

namespace Price

/-- Whether a price is lower: by the objective, then in bytes. -/
def lt (a b : Price) : Bool := a.value < b.value || (a.value == b.value && a.size < b.size)

end Price

/-- The runs of code that its gas is weighed over against its deposit. -/
def runs : Int := 200

/-- A cost weighed by the objective. -/
def price (fork : Evm.Fork) (weight : Weight) (cost : Cost) : Price :=
  let execution := if weight = .counted then runs * cost.gas else 0
  { value := (fork.system.depositPerByte : Int) * cost.bytes + execution
    size := cost.bytes }

/-- Whether code of the first price should replace code of the second: it
costs less by the objective, and has no more bytes. -/
def better (new old : Price) : Bool := new.size ≤ old.size && new.lt old

end Omegyu.Compile.Assembly
