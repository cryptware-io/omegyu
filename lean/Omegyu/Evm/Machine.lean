import Omegyu.Crypto.Keccak
import Omegyu.Evm.Block
import Omegyu.Evm.Opcode
import Omegyu.Evm.Creation

/-!
# An executable EVM

An interpreter of code, for running what the compiler emits inside Lean.
It models accounts, storage, transient storage, memory, logs and message
calls between accounts, nested at most 1024 deep as on the EVM.  It does not
meter gas, so `GAS` reads a constant. SELFDESTRUCT needs transaction
history and is unavailable to the unmetered interpreter. The message
supplies the precompile table.

Stand-ins for gas bound a run instead: a number of steps, and the `Limits`
of memory and of the stack.  A run that reaches one ends the whole
transaction, even in a callee, where a real node would fail the call alone:
the interpreter cannot tell what gas would have done there, so such a run
claims nothing, and a run that ends otherwise ends the same with more steps
or without the limits (`Omegyu/Evm/Law/Machine.lean`).
-/

namespace Omegyu.Evm

/-- A message call: the code to run and the context it runs in. -/
structure Message where
  /-- The account whose storage and balance the code acts on. -/
  self : Address
  code : ByteArray
  /-- The account supplying the code, even under delegation. Creation
  runs the supplied init code and has no code account. -/
  codeAddress : Option Address := some self
  caller : Address
  origin : Address
  tx : Transaction := {}
  value : U256 := 0
  data : ByteArray := .empty
  /-- Whether the call may change state. -/
  static : Bool := false
  deriving Inhabited

/-- Why a call failed: an exceptional halt, or a limit of this interpreter. -/
inductive Fault where
  /-- The steps the run was given ran out. -/
  | outOfSteps
  /-- An access reached past the memory the limits allow. -/
  | memoryLimit
  /-- The stack would hold more words than the limits allow. -/
  | stackOverflow
  | stackUnderflow
  | invalidJump
  | invalidInstruction
  | initCodeSize
  /-- An instruction this interpreter does not model. -/
  | notModelled
  /-- A change of state in a static call. -/
  | staticWrite
  /-- Ether sent from a static call. -/
  | staticValue
  /-- A copy of return data past its end. -/
  | returnDataBounds
  /-- A call made `callDepth` calls deep, which fails without running. -/
  | callDepth
  deriving DecidableEq, Repr, Inhabited

namespace Fault

/-- How a fault is reported. -/
protected def toString : Fault → String
  | outOfSteps => "out of steps"
  | memoryLimit => "memory limit"
  | stackOverflow => "stack overflow"
  | stackUnderflow => "stack underflow"
  | invalidJump => "invalid jump"
  | invalidInstruction => "invalid instruction"
  | initCodeSize => "init code too large"
  | notModelled => "instruction not modelled"
  | staticWrite => "state change in a static call"
  | staticValue => "value in a static call"
  | returnDataBounds => "return data out of bounds"
  | callDepth => "call depth"

instance : ToString Fault := ⟨Fault.toString⟩

/-- Whether a fault is one of the stand-ins for gas, which the meaning of a
contract does not model: it ends the transaction, even in a callee. -/
def exhausts : Fault → Bool
  | outOfSteps | memoryLimit | stackOverflow => true
  | _ => false

end Fault

/-- How a call ended. -/
inductive Outcome where
  | returned (data : ByteArray)
  | reverted (data : ByteArray)
  /-- An exceptional halt, or a limit of this interpreter. -/
  | failed (fault : Fault)
  deriving Inhabited

/-- Whether a call ended by a fault that `Fault.exhausts`. -/
def Outcome.exhausted : Outcome → Bool
  | .failed fault => fault.exhausts
  | _ => false

/-- The end of a call and the world after it: the world before it unless
the call returned. -/
structure Result where
  outcome : Outcome
  world : World
  deriving Inhabited

/-- Memory, which grows in words as it is touched. -/
structure Memory where
  bytes : ByteArray := .empty
  deriving Inhabited

namespace Memory

/-- No access may reach past this many bytes: the stand-in for the gas that
bounds memory on a real node. -/
def limit : Nat := 1 <<< 24

/-- Grows the memory to cover an access; an empty access touches nothing. -/
def touch (m : Memory) (offset size : Nat) : Memory :=
  if size = 0 then m
  else
    let needed := (offset + size + 31) / 32 * 32
    if needed ≤ m.bytes.size then m
    else ⟨m.bytes ++ ByteArray.mk (Array.replicate (needed - m.bytes.size) 0)⟩

def read (m : Memory) (offset size : Nat) : ByteArray :=
  ByteArray.slicePadded m.bytes offset size

def write (m : Memory) (offset : Nat) (data : ByteArray) : Memory :=
  let m := m.touch offset data.size
  ⟨data.copySlice 0 m.bytes offset data.size⟩

/-- The offset and size of an access of `size` bytes from `offset`, both
zero when the size is: an empty access reaches nothing. -/
def range (offset size : U256) : Nat × Nat :=
  if size = 0 then (0, 0) else (offset.toNat, size.toNat)

end Memory

/-- The limits a run checks: the bytes of memory an access may reach, the
stand-in for the gas that bounds memory on a real node, and the words the
stack may hold.  `none` checks nothing. -/
structure Limits where
  memory : Option Nat := some Memory.limit
  stack : Option Nat := some 1024
  deriving Inhabited

namespace Limits

/-- The limits a run checks unless told otherwise. -/
def machine : Limits := {}

/-- No limits: a run under the machine's that reaches none runs the same. -/
def unbounded : Limits := { memory := none, stack := none }

/-- Whether an access, an offset and a size, stays within the limit. -/
def allows (limits : Limits) (range : Nat × Nat) : Bool :=
  range.2 == 0 ||
    match limits.memory with
    | none => true
    | some bytes => range.1 + range.2 ≤ bytes

/-- Whether a stack of `size` words is over the limit. -/
def overflows (limits : Limits) (size : Nat) : Bool :=
  match limits.stack with
  | none => false
  | some words => words < size

end Limits

/-- The decoder also determines instruction boundaries for jump analysis. -/
abbrev Decoder := ByteArray → Nat → Op

/-- The positions of code that hold a `JUMPDEST` instruction, not the data
of a push. -/
def jumpdests (code : ByteArray) (decode : Decoder := Op.decode) : Array Bool := Id.run do
  let mut valid := Array.replicate code.size false
  let mut position := 0
  for _ in [0:code.size] do
    if position < code.size then
      let op := decode code position
      if op == .jumpdest then valid := valid.set! position true
      position := position + op.size
  return valid

/-- What an instruction changes of a running call besides its stack and its
program counter. -/
structure Scene where
  memory : Memory := {}
  /-- What the last call made by this one returned. -/
  returndata : ByteArray := .empty
  world : World
  deriving Inhabited

/-- The state of a running call. -/
structure Frame extends Scene where
  msg : Message
  block : Block
  jumpdests : Array Bool
  pc : Nat := 0
  stack : List U256 := []
  deriving Inhabited

private def ofBool (b : Bool) : U256 := if b then 1 else 0

/-- `base ^ exponent` modulo `2 ^ 256`, by squaring. -/
def Op.expMod (base exponent : U256) : U256 := Id.run do
  let mut result : U256 := 1
  let mut b := base
  let mut e := exponent.toNat
  for _ in [0:256] do
    if e % 2 == 1 then result := result * b
    b := b * b
    e := e / 2
  return result

private def signExtend (index value : U256) : U256 :=
  if index.toNat ≥ 31 then value
  else (value.setWidth (8 * (index.toNat + 1))).signExtend 256

namespace Scene

/-- The scene after a call that returned `data`, copied into `outSize` bytes
at `outOffset`, with `world` after it. -/
def resumed (s : Scene) (outOffset outSize : Nat) (data : ByteArray) (world : World) : Scene :=
  let copied := data.extract 0 (min outSize data.size)
  { s with
    memory := (s.memory.touch outOffset outSize).write outOffset copied
    returndata := data
    world }

/-- The word a call leaves, 1 when it succeeded and 0 otherwise, and the
scene its caller resumes in: in the world the callee left if it returned,
else in the caller's. -/
def afterCall (s : Scene) (outOffset outSize : Nat) : Outcome → World → U256 × Scene
  | .returned data, world => (1, s.resumed outOffset outSize data world)
  | .reverted data, _ => (0, s.resumed outOffset outSize data s.world)
  | .failed _, _ => (0, s.resumed outOffset outSize .empty s.world)

/-- A depth refusal precedes the nonce reservation. After entry only a
revert exposes bytes to the creator. Success installs the returned code. -/
def afterCreate (s : Scene) (target : Address) (start : Creation.Start)
    (outcome : Outcome) (after : World) : U256 × Scene :=
  let failed (w : World) (data : ByteArray) := ((0 : U256), { s with world := w, returndata := data })
  match outcome, start with
  | .failed .callDepth, _ => failed s.world .empty
  | _, .refused rollback => failed rollback .empty
  | .reverted data, .enter rollback _ => failed rollback data
  | .failed _, .enter rollback _ => failed rollback .empty
  | .returned code, .enter rollback _ =>
    if code.size > 24576 ∨ code.data[0]? = some 0xef then failed rollback .empty
    else (target.toWord, { s with world := after.installCode target code, returndata := .empty })

end Scene

/-- What an instruction does once it has its operands and its memory. -/
inductive Effect where
  /-- Goes on in `scene` with the words `leaves` on the stack, the top
  first. -/
  | next (leaves : List U256) (scene : Scene)
  | halt (outcome : Outcome)
  /-- A child frame and the word and scene its parent resumes with. -/
  | invoke (msg : Message) (world : World) (resume : Outcome → World → U256 × Scene)

/-- Message calls copy the reply into the requested output buffer. -/
def Effect.call (msg : Message) (world : World) (s : Scene) (off size : Nat) : Effect :=
  .invoke msg world (s.afterCall off size)

/-- A refused creation uses the empty-code path of `answer` to check
depth without running a constructor. The continuation always pushes zero
on refusal. Depth determines whether a collision consumed a nonce. -/
def Effect.create (parent : Message) (s : Scene) (value : U256) (init : ByteArray)
    (salt : Option U256) : Effect :=
  let target := Creation.address parent.self (s.world.account parent.self).nonce init salt
  let start := s.world.beginCreation parent.self target value
  let (code, world) := match start with
    | .refused _ => (ByteArray.empty, s.world)
    | .enter _ initial => (init, initial)
  .invoke { self := target, code, codeAddress := none, caller := parent.self, origin := parent.origin, tx := parent.tx,
            value } world (s.afterCreate target start)

/-- What an instruction does with its operands: a fault, or the ranges of
memory it reaches and its effect, computed once the limits allow them. -/
inductive Plan where
  | fault (fault : Fault)
  | reach (ranges : List (Nat × Nat)) (effect : Unit → Effect)

/-- The effect of a plan under some limits. -/
def Limits.perform (limits : Limits) : Plan → Effect
  | .fault fault => .halt (.failed fault)
  | .reach ranges effect =>
    if ranges.all limits.allows then effect () else .halt (.failed .memoryLimit)

/-- The `count` words on top of a stack and the words under them, or `none`
when it holds fewer. -/
def operands? {α : Type} (count : Nat) (stack : List α) : Option (List α × List α) :=
  if count ≤ stack.length then some (stack.take count, stack.drop count) else none

/-- EIP-161 account emptiness controls EXTCODEHASH and new-account gas. -/
def Account.dead (a : Account) : Bool :=
  a.nonce == 0 && a.balance == 0 && a.code.size == 0

namespace Op

/-- How a frame runs an instruction: a jump, a conditional jump, `PC`, which
reads the counter, a move of the stack's words, whatever they are, or an
operation on the words it takes (`plan`). -/
inductive Kind where
  | jump
  | jumpi
  | counter
  | move
  | operation
  deriving DecidableEq, Repr

def kind : Op → Kind
  | jump => .jump
  | jumpi => .jumpi
  | pc => .counter
  | pop | dup _ | swap _ => .move
  | _ => .operation

/-- The words an operation takes off the stack. -/
def takes : Op → Nat
  | stop | jumpdest | invalid | pc
  | address | origin | caller | callvalue | calldatasize | codesize | gasprice
  | returndatasize | coinbase | timestamp | number | prevrandao | gaslimit | chainid
  | selfbalance | basefee | blobbasefee | msize | gas | push _ _ => 0
  | iszero | not | balance | calldataload | extcodesize | extcodehash | blockhash
  | blobhash | mload | sload | tload | jump | pop | selfdestruct => 1
  | add | mul | sub | div | sdiv | mod | smod | exp | signextend | lt | gt | slt | sgt
  | eq | and | or | xor | .byte | shl | shr | sar | keccak256 | mstore | mstore8 | sstore
  | tstore | jumpi | «return» | revert => 2
  | addmod | mulmod | calldatacopy | codecopy | returndatacopy | mcopy | create => 3
  | extcodecopy | create2 => 4
  | dup n => n.val + 1
  | swap n => n.val + 2
  | log n => n.val + 2
  | delegatecall | staticcall => 6
  | call | callcode => 7

/-- The stack after `POP`, `DUP` or `SWAP` moves its words; `none` when it
holds too few, or for another instruction. -/
def move {α : Type} : Op → List α → Option (List α)
  | pop, _ :: rest => some rest
  | dup n, stack => stack[n.val]?.map (· :: stack)
  | swap n, top :: rest => rest[n.val]?.map fun deep => deep :: rest.set n.val top
  | _, _ => none

/-- What an operation does with its operands, the top first, in a scene of
a call of `msg` in `block`.  The jumps, `PC` and the moves of the stack are
the frame's (`kind`). -/
def plan (op : Op) (msg : Message) (block : Block) (s : Scene) (args : List U256) : Plan :=
  let self := msg.self
  let done (e : Effect) : Plan := .reach [] fun _ => e
  let result (value : U256) : Plan := done (.next [value] s)
  let unary (g : U256 → U256) : Plan :=
    match args with
    | [a] => result (g a)
    | _ => .fault .stackUnderflow
  let binary (g : U256 → U256 → U256) : Plan :=
    match args with
    | [a, b] => result (g a b)
    | _ => .fault .stackUnderflow
  let ternary (g : U256 → U256 → U256 → U256) : Plan :=
    match args with
    | [a, b, c] => result (g a b c)
    | _ => .fault .stackUnderflow
  /- Reaches `size` bytes of memory from `offset`. -/
  let within (offset size : U256) (k : Nat → Nat → Effect) : Plan :=
    let r := Memory.range offset size
    .reach [r] fun _ => k r.1 r.2
  /- Copies `size` bytes of `source` from `from_` to memory at `offset`. -/
  let copy (source : ByteArray) (offset from_ size : U256) : Plan :=
    within offset size fun o n =>
      .next [] { s with memory := s.memory.write o (ByteArray.slicePadded source from_.toNat n) }
  let writing (k : Plan) : Plan := if msg.static then .fault .staticWrite else k
  /- Reaches the input and the output of a call, and calls as `k` says with
  the input's memory touched and its bytes. -/
  let calling (inOffset inSize outOffset outSize : U256)
      (k : Scene → ByteArray → Nat → Nat → Effect) : Plan :=
    let i := Memory.range inOffset inSize
    let o := Memory.range outOffset outSize
    .reach [i, o] fun _ =>
      let s := { s with memory := s.memory.touch i.1 i.2 }
      k s (s.memory.read i.1 i.2) o.1 o.2
  let creating (value offset size : U256) (salt : Option U256) : Plan :=
    writing <| if size.toNat > 49152 then .fault .initCodeSize
      else within offset size fun o n =>
        .create msg { s with memory := s.memory.touch o n } value (s.memory.read o n) salt
  match op with
  | stop => done (.halt (.returned .empty))
  | add => binary (· + ·)
  | mul => binary (· * ·)
  | sub => binary (· - ·)
  | div => binary fun a b => if b = 0 then 0 else a / b
  | sdiv => binary fun a b => if b = 0 then 0 else a.sdiv b
  | mod => binary fun a b => if b = 0 then 0 else a % b
  | smod => binary fun a b => if b = 0 then 0 else a.srem b
  | addmod => ternary fun a b n =>
    if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat + b.toNat) % n.toNat)
  | mulmod => ternary fun a b n =>
    if n = 0 then 0 else BitVec.ofNat 256 (a.toNat * b.toNat % n.toNat)
  | exp => binary expMod
  | signextend => binary signExtend
  | lt => binary fun a b => ofBool (a < b)
  | gt => binary fun a b => ofBool (b < a)
  | slt => binary fun a b => ofBool (a.slt b)
  | sgt => binary fun a b => ofBool (b.slt a)
  | eq => binary fun a b => ofBool (a == b)
  | iszero => unary fun a => ofBool (a == 0)
  | and => binary (· &&& ·)
  | or => binary (· ||| ·)
  | xor => binary (· ^^^ ·)
  | not => unary (~~~ ·)
  | .byte => binary fun i x =>
    if i.toNat ≥ 32 then 0 else (x >>> (8 * (31 - i.toNat))) &&& 0xff
  -- Zero from 256 on, tested first: Lean would build the shifted number.
  | shl => binary fun shift value => if shift.toNat < 256 then value <<< shift.toNat else 0
  | shr => binary fun shift value => value >>> shift.toNat
  | sar => binary fun shift value => value.sshiftRight shift.toNat
  | keccak256 =>
    match args with
    | [offset, size] =>
      within offset size fun o n =>
        .next [U256.ofBytes (Keccak.hash (s.memory.read o n))]
          { s with memory := s.memory.touch o n }
    | _ => .fault .stackUnderflow
  | address => result (Address.toWord self)
  | balance => unary fun a => (s.world.account (Address.ofWord a)).balance
  | origin => result (Address.toWord msg.origin)
  | caller => result (Address.toWord msg.caller)
  | callvalue => result msg.value
  | calldataload => unary fun i =>
    if i.toNat ≥ msg.data.size then 0
    else U256.ofBytes (ByteArray.slicePadded msg.data i.toNat 32)
  | calldatasize => result (BitVec.ofNat 256 msg.data.size)
  | calldatacopy =>
    match args with
    | [offset, from_, size] => copy msg.data offset from_ size
    | _ => .fault .stackUnderflow
  | codesize => result (BitVec.ofNat 256 msg.code.size)
  | codecopy =>
    match args with
    | [offset, from_, size] => copy msg.code offset from_ size
    | _ => .fault .stackUnderflow
  | gasprice => result msg.tx.gasPrice
  | extcodesize => unary fun a =>
    BitVec.ofNat 256 (s.world.account (Address.ofWord a)).code.size
  | extcodecopy =>
    match args with
    | [a, offset, from_, size] => copy (s.world.account (Address.ofWord a)).code offset from_ size
    | _ => .fault .stackUnderflow
  | returndatasize => result (BitVec.ofNat 256 s.returndata.size)
  | returndatacopy =>
    match args with
    | [offset, from_, size] =>
      if from_.toNat + size.toNat > s.returndata.size then .fault .returnDataBounds
      else copy s.returndata offset from_ size
    | _ => .fault .stackUnderflow
  | extcodehash => unary fun a =>
    let account := s.world.account (Address.ofWord a)
    if account.dead then 0 else U256.ofBytes (Keccak.hash account.code)
  | blockhash => unary block.hashAt
  | coinbase => result (Address.toWord block.coinbase)
  | timestamp => result block.timestamp
  | number => result block.number
  | prevrandao => result block.prevrandao
  | gaslimit => result block.gasLimit
  | chainid => result block.chainId
  | selfbalance => result (s.world.account self).balance
  | basefee => result block.basefee
  | blobhash => unary msg.tx.blobHash
  | blobbasefee => result block.blobbasefee
  | mload =>
    match args with
    | [offset] =>
      within offset 32 fun o _ =>
        .next [U256.ofBytes (s.memory.read o 32)] { s with memory := s.memory.touch o 32 }
    | _ => .fault .stackUnderflow
  | mstore =>
    match args with
    | [offset, value] =>
      within offset 32 fun o _ => .next [] { s with memory := s.memory.write o value.toBytes }
    | _ => .fault .stackUnderflow
  | mstore8 =>
    match args with
    | [offset, value] =>
      within offset 1 fun o _ =>
        .next [] { s with memory := s.memory.write o (ByteArray.mk #[UInt8.ofNat value.toNat]) }
    | _ => .fault .stackUnderflow
  | sload => unary fun key => s.world.sload self key
  | sstore =>
    match args with
    | [key, value] => writing (done (.next [] { s with world := s.world.sstore self key value }))
    | _ => .fault .stackUnderflow
  | msize => result (BitVec.ofNat 256 s.memory.bytes.size)
  | gas => result referenceGasWord
  | jumpdest => done (.next [] s)
  | tload => unary fun key => s.world.tload self key
  | tstore =>
    match args with
    | [key, value] => writing (done (.next [] { s with world := s.world.tstore self key value }))
    | _ => .fault .stackUnderflow
  | mcopy =>
    match args with
    | [offset, from_, size] =>
      let source := Memory.range from_ size
      let target := Memory.range offset size
      .reach [source, target] fun _ =>
        if size = 0 then .next [] s
        else
          let expanded := s.memory.touch source.1 source.2
          .next [] { s with
            memory := expanded.write target.1 (expanded.read source.1 source.2) }
    | _ => .fault .stackUnderflow
  | push _ value => result value
  | log _ =>
    match args with
    | offset :: size :: topics =>
      writing <| within offset size fun o n =>
        let log : Log := { address := self, topics, data := s.memory.read o n }
        .next [] { s with
          memory := s.memory.touch o n
          world := { s.world with logs := s.world.logs.push log } }
    | _ => .fault .stackUnderflow
  | call =>
    match args with
    | [_gas, to, value, inOffset, inSize, outOffset, outSize] =>
      if msg.static ∧ value ≠ 0 then .fault .staticValue
      else
        calling inOffset inSize outOffset outSize fun s data oo os =>
          let target := Address.ofWord to
          match s.world.transfer self target value with
          | none => .next [0] (s.resumed oo os .empty s.world)
          | some world =>
            .call
              { self := target, code := s.world.executable target, caller := self
                origin := msg.origin, tx := msg.tx, value, data, static := msg.static }
              world s oo os
    | _ => .fault .stackUnderflow
  | staticcall =>
    match args with
    | [_gas, to, inOffset, inSize, outOffset, outSize] =>
      calling inOffset inSize outOffset outSize fun s data oo os =>
        let target := Address.ofWord to
        .call
          { self := target, code := s.world.executable target, caller := self
            origin := msg.origin, tx := msg.tx, data, static := true }
          s.world s oo os
    | _ => .fault .stackUnderflow
  | delegatecall =>
    match args with
    | [_gas, to, inOffset, inSize, outOffset, outSize] =>
      calling inOffset inSize outOffset outSize fun s data oo os =>
        .call { msg with code := s.world.executable (Address.ofWord to),
                         codeAddress := some (Address.ofWord to), data }
          s.world s oo os
    | _ => .fault .stackUnderflow
  | «return» =>
    match args with
    | [offset, size] => within offset size fun o n => .halt (.returned (s.memory.read o n))
    | _ => .fault .stackUnderflow
  | revert =>
    match args with
    | [offset, size] => within offset size fun o n => .halt (.reverted (s.memory.read o n))
    | _ => .fault .stackUnderflow
  | invalid => .fault .invalidInstruction
  | create =>
    match args with
    | [value, offset, size] => creating value offset size none
    | _ => .fault .stackUnderflow
  | create2 =>
    match args with
    | [value, offset, size, salt] => creating value offset size (some salt)
    | _ => .fault .stackUnderflow
  | callcode =>
    match args with
    | [_gas, to, value, inOffset, inSize, outOffset, outSize] =>
      calling inOffset inSize outOffset outSize fun s data oo os =>
        if (s.world.account self).balance < value then
          .next [0] (s.resumed oo os .empty s.world)
        else
          let target := Address.ofWord to
          .call { msg with caller := self, code := s.world.executable target,
                           codeAddress := some target, value, data }
            s.world s oo os
    | _ => .fault .stackUnderflow
  | selfdestruct => .fault .notModelled
  -- Run by the frame itself.
  | jump | jumpi | pc | pop | dup _ | swap _ => .fault .invalidInstruction

end Op

/-- Budget of a native child in the reference machine. DELEGATECALL
inherits the frame's value but makes no payment. Creation has no operand. -/
def Op.budget (op : Op) (args : List U256) : Option Nat :=
  match op, args with
  | .call, operand :: _ :: value :: _ | .callcode, operand :: _ :: value :: _ =>
    some (requestedGas operand value)
  | .staticcall, operand :: _ | .delegatecall, operand :: _ => some (requestedGas operand)
  | _, _ => none

/-- A call this frame makes, and how the frame goes on with its result. -/
structure Subcall where
  budget : Option Nat
  msg : Message
  /-- The world the callee starts in, value transferred. -/
  world : World
  resume : Outcome → World → Frame

/-- One instruction's effect. -/
inductive Step where
  | next (frame : Frame)
  | halt (outcome : Outcome)
  | call (subcall : Subcall)

private def fail (fault : Fault) : Step := .halt (.failed fault)

namespace Frame

/-- Goes on at `pc` in a scene with a stack, unless the stack is over the
limit. -/
def advance (limits : Limits) (f : Frame) (pc : Nat) (scene : Scene) (stack : List U256) : Step :=
  if limits.overflows stack.length then fail .stackOverflow
  else .next { f with toScene := scene, pc, stack }

/-- The same operation supplies memory requests and the effect paid for. -/
abbrev Planner := Op → Message → Block → Scene → List U256 → Plan

/-- Runs an operation on the words it takes. -/
def operate (limits : Limits) (f : Frame) (op : Op) (plan : Planner := Op.plan) : Step :=
  match operands? op.takes f.stack with
  | none => fail .stackUnderflow
  | some (args, rest) =>
    match limits.perform (plan op f.msg f.block f.toScene args) with
    | .next leaves scene => f.advance limits (f.pc + op.size) scene (leaves ++ rest)
    | .halt outcome => .halt outcome
    | .invoke msg world resume =>
      .call
        { budget := op.budget args, msg, world
          resume := fun outcome world =>
            let (word, scene) := resume outcome world
            { f with toScene := scene, pc := f.pc + op.size, stack := word :: rest } }

end Frame

/-- Runs the instruction at the program counter. -/
def step (f : Frame) (limits : Limits := .machine) (decode : Decoder := Op.decode)
    (plan : Frame.Planner := Op.plan) : Step :=
  let op := decode f.msg.code f.pc
  match op.kind with
  | .jump =>
    match f.stack with
    | target :: rest =>
      if f.jumpdests.getD target.toNat false then .next { f with pc := target.toNat, stack := rest }
      else fail .invalidJump
    | [] => fail .stackUnderflow
  | .jumpi =>
    match f.stack with
    | target :: condition :: rest =>
      if condition = 0 then .next { f with pc := f.pc + 1, stack := rest }
      else if f.jumpdests.getD target.toNat false then
        .next { f with pc := target.toNat, stack := rest }
      else fail .invalidJump
    | _ => fail .stackUnderflow
  | .counter => f.advance limits (f.pc + op.size) f.toScene (BitVec.ofNat 256 f.pc :: f.stack)
  | .move =>
    match op.move f.stack with
    | some stack => f.advance limits (f.pc + op.size) f.toScene stack
    | none => fail .stackUnderflow
  | .operation => f.operate limits op plan

/-- How deep calls nest: a call made from this depth fails without running,
as on the EVM. -/
def callDepth : Nat := 1024

/-- How the end of a callee's frame ends its call for the caller: the
outcome and the world the caller resumes with, or, when the callee exhausted
a stand-in for gas, the result that ends the transaction. -/
def Result.settle (result : Result) : Except Result (Outcome × World) :=
  if result.outcome.exhausted then .error result else .ok (result.outcome, result.world)

/-- Chain-native functions have no bytecode. The address supplying
code selects the function. An ordinary empty account accepts the call. -/
def Message.noCode (msg : Message) (budget : Option Nat) : Outcome :=
  match msg.codeAddress.bind msg.tx.precompiles with
  | none => .returned .empty
  | some run =>
    match run budget msg.data.data.toList with
    | some bytes => .returned ⟨bytes.val.toArray⟩
    | none => .reverted .empty

/-- How a call made `depth` calls deep ends for its caller, given the run of
the callee's frame: as the callee's end settles it, unless it fails for its
depth or the account has no bytecode. -/
def answer (budget : Option Nat) (depth : Nat) (msg : Message) (world : World) (callee : Unit → Result) :
    Except Result (Outcome × World) :=
  if callDepth ≤ depth then .ok (.failed .callDepth, world)
  else if msg.code.size = 0 then .ok (msg.noCode budget, world)
  else (callee ()).settle

/-- The frame that starts to run a message. -/
def Frame.enter (block : Block) (msg : Message) (world : World)
    (decode : Decoder := Op.decode) : Frame :=
  { msg, block, jumpdests := Evm.jumpdests msg.code decode, world }

/-- Runs a frame `depth` calls deep for at most `fuel` steps, each call it
makes with the steps left; `start` is the world the frame started in, which
an end other than a return restores. -/
def Frame.run (limits : Limits) : Nat → Nat → World → Frame → Result
  | 0, _, start, _ => ⟨.failed .outOfSteps, start⟩
  | fuel + 1, depth, start, f =>
    match step f limits with
    | .next f => run limits fuel depth start f
    | .halt (.returned data) => ⟨.returned data, f.world⟩
    | .halt outcome => ⟨outcome, start⟩
    | .call sub =>
      let callee _ := run limits fuel (depth + 1) sub.world (.enter f.block sub.msg sub.world)
      match answer sub.budget depth sub.msg sub.world callee with
      | .ok (outcome, world) => run limits fuel depth start (sub.resume outcome world)
      | .error result => ⟨result.outcome, start⟩

/-- Runs a message for at most `fuel` steps on each path through the calls
it makes.  Empty code consults the native table. -/
def execute (fuel : Nat) (block : Block) (msg : Message) (world : World)
    (limits : Limits := .machine) : Result :=
  if msg.code.size = 0 then ⟨msg.noCode none, world⟩
  else Frame.run limits fuel 0 world (.enter block msg world)

end Omegyu.Evm
