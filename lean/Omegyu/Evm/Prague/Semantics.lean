import Omegyu.Evm.Machine

/-!
# Prague instruction postconditions

Specify the resulting frame directly from the stack and invocation.
An instruction either terminates, has one next frame, or supplies a
child and a continuation for every possible reply. Pricing determines
which transitions may execute. GAS takes the residual as a parameter.
The journal-dependent SELFDESTRUCT settlement belongs to the meter.
-/

namespace Omegyu.Evm.Prague.Semantics

abbrev Stack := List U256

def fault (reason : Fault) : Step := .halt (.failed reason)

def pop (xs : Stack) (k : U256 → Stack → Step) : Step :=
  match xs with
  | [] => fault .stackUnderflow
  | x :: rest => k x rest

def next (f : Frame) (xs : Stack) (scene : Scene) (width := 1) : Step :=
  if xs.length > 1024 then fault .stackOverflow
  else .next { f with toScene := scene, stack := xs, pc := f.pc + width }

def push (f : Frame) (x : U256) (width := 1) : Step :=
  next f (x :: f.stack) f.toScene width

def one (f : Frame) (op : U256 → U256) : Step :=
  pop f.stack fun a xs => next f (op a :: xs) f.toScene

def two (f : Frame) (op : U256 → U256 → U256) : Step :=
  pop f.stack fun a ys => pop ys fun b xs => next f (op a b :: xs) f.toScene

/-- The modulus is applied to the untruncated natural result. -/
def modular (f : Frame) (op : Nat → Nat → Nat) : Step :=
  pop f.stack fun a zs => pop zs fun b ys => pop ys fun n xs =>
    let v := if n = 0 then 0 else op a.toNat b.toNat % n.toNat
    next f (BitVec.ofNat 256 v :: xs) f.toScene

def flag (p : Bool) : U256 := if p then 1 else 0

def jumpTo (f : Frame) (dest : U256) (xs : Stack) : Step :=
  if f.jumpdests.getD dest.toNat false then .next { f with pc := dest.toNat, stack := xs }
  else fault .invalidJump

def ancestor (b : Block) (h : U256) : U256 :=
  if b.number.toNat ≤ h.toNat ∨ h.toNat + 256 < b.number.toNat then 0
  else b.history[b.number.toNat - h.toNat - 1]?.getD 0

def write (f : Frame) (s : Step) : Step :=
  if f.msg.static then fault .staticWrite else s

/-- Copy a slice with right zero padding. Only RETURNDATACOPY demands
a fully present source, even when the requested length is zero. -/
def copy (f : Frame) (src : ByteArray) (args : Stack) (strict := false) : Step :=
  pop args fun dst ys => pop ys fun pos zs => pop zs fun len xs =>
    if strict && decide (src.size < pos.toNat + len.toNat) then fault .returnDataBounds
    else
      let (o, n) := Memory.range dst len
      let bytes := ByteArray.slicePadded src pos.toNat n
      next f xs { f.toScene with memory := f.memory.write o bytes }

def viewBytes (f : Frame) (k : ByteArray → Step) : Step :=
  pop f.stack fun start ys => pop ys fun len _ =>
    let (o, n) := Memory.range start len
    k (f.memory.read o n)

def emit (f : Frame) (count : Nat) : Step :=
  pop f.stack fun offset ys => pop ys fun len tail =>
    if count ≤ tail.length then
      let (o, n) := Memory.range offset len
      let event : Log := ⟨f.msg.self, tail.take count, f.memory.read o n⟩
      write f <| next f (tail.drop count) {
        f.toScene with
          memory := f.memory.touch o n,
          world := { f.world with logs := f.world.logs.push event } }
    else fault .stackUnderflow

/-- A continuation is total in the child's result. Only success can
commit child state. REVERT still exposes bytes to the caller. -/
def resume (f : Frame) (xs : Stack) (input : Memory) (dst len : Nat)
    (status : Outcome) (after : World) : Frame :=
  let commit (ok : U256) (w : World) (bytes : ByteArray) :=
    let prefixBytes := bytes.extract 0 (min len bytes.size)
    { f with
        world := w, returndata := bytes, pc := f.pc + 1, stack := ok :: xs,
        memory := (input.touch dst len).write dst prefixBytes }
  match status with
  | .returned data => commit 1 after data
  | .reverted data => commit 0 f.world data
  | .failed _ => commit 0 f.world .empty

inductive Convention where
  | call (amount : U256)
  | code (amount : U256)
  | delegate
  | static

/-- A common input and output window for the four message calls.
The convention determines the code account, storage owner, payer and
the CALLER, CALLVALUE and static context seen by the child. -/
def message (f : Frame) (operand to : U256) (kind : Convention) (args : Stack) : Step :=
  pop args fun start a => pop a fun size b => pop b fun dst c => pop c fun len xs =>
    let (i, n) := Memory.range start size
    let (o, m) := Memory.range dst len
    let mem := f.memory.touch i n
    let target := Address.ofWord to
    let parent := f.msg
    let base : Message := {
      self := target, caller := parent.self, origin := parent.origin, tx := parent.tx,
      code := f.world.executable target, data := mem.read i n, static := parent.static }
    let request (msg : Message) (world : World) :=
      let payment := match kind with
        | .call amount | .code amount => amount
        | .static | .delegate => 0
      Step.call ⟨some (requestedGas operand payment), msg, world, resume f xs mem o m⟩
    let refusal := next f (0 :: xs) {
      world := f.world, returndata := .empty,
      memory := (mem.touch o m).write o (.empty : ByteArray) }
    match kind with
    | .call amount =>
      if parent.static ∧ amount ≠ 0 then fault .staticValue
      else match f.world.transfer parent.self target amount with
        | none => refusal
        | some paid => request { base with value := amount } paid
    | .code amount =>
      if (f.world.account parent.self).balance < amount then refusal
      else request { base with self := parent.self, value := amount } f.world
    | .delegate =>
      request { base with self := parent.self, caller := parent.caller, value := parent.value } f.world
    | .static => request { base with static := true } f.world

def created (f : Frame) (xs : Stack) (mem : Memory) (atAddr : Address) (entry : Creation.Start)
    (result : Outcome) (after : World) : Frame :=
  let exit (v : U256) (w : World) (data : ByteArray) :=
    { f with pc := f.pc + 1, stack := v :: xs, memory := mem, world := w, returndata := data }
  match result with
  | .failed .callDepth => exit 0 f.world .empty
  | other =>
    match entry with
    | .refused w => exit 0 w .empty
    | .enter rollback _ =>
      match other with
      | .returned code =>
        if code.size > 24576 ∨ code.data[0]? = some 0xef then exit 0 rollback .empty
        else exit atAddr.toWord (after.installCode atAddr code) .empty
      | .reverted data => exit 0 rollback data
      | .failed _ => exit 0 rollback .empty

def create (f : Frame) (value offset size : U256) (salt : Option U256) (xs : Stack) : Step :=
  let (o, n) := Memory.range offset size
  let init := f.memory.read o n
  let sender := f.msg.self
  let target := Creation.address sender (f.world.account sender).nonce init salt
  let entry := f.world.beginCreation sender target value
  let start (world : World) (code : ByteArray) : Step :=
    .call ⟨none, {
      self := target, code, codeAddress := none, caller := sender, origin := f.msg.origin,
      tx := f.msg.tx, value }, world, created f xs (f.memory.touch o n) target entry⟩
  write f <| if size.toNat > 49152 then fault .initCodeSize
    else match entry with
      | .refused _ => start f.world .empty
      | .enter _ funded => start funded init

/-- Total over the opcode type. An extension must supply an outcome here
and an agreement proof before it can enter the Prague specification. -/
def effect (f : Frame) (gas : Nat) : Op → Step
  | .stop => .halt (.returned .empty)
  | .add => two f fun a b => BitVec.ofNat 256 (a.toNat + b.toNat)
  | .mul => two f fun a b => BitVec.ofNat 256 (a.toNat * b.toNat)
  | .sub => two f fun a b => BitVec.ofNat 256 (2 ^ 256 - b.toNat + a.toNat)
  | .div => two f fun a b => BitVec.ofNat 256 (a.toNat / b.toNat)
  | .sdiv => two f fun a b => BitVec.ofInt 256 (a.toInt.tdiv b.toInt)
  | .mod => two f fun a b => if b = 0 then 0 else BitVec.ofNat 256 (a.toNat % b.toNat)
  | .smod => two f fun a b => if b = 0 then 0 else BitVec.ofInt 256 (a.toInt.tmod b.toInt)
  | .addmod => modular f (· + ·)
  | .mulmod => modular f (· * ·)
  | .exp => two f fun a b => BitVec.ofNat 256 (a.toNat ^ b.toNat)
  | .signextend => two f fun i x =>
    if i.toNat ≥ 31 then x else (x.setWidth (8 * (i.toNat + 1))).signExtend 256
  | .lt => two f fun a b => flag (decide (a.toNat < b.toNat))
  | .gt => two f fun a b => flag (decide (b.toNat < a.toNat))
  | .slt => two f fun a b => flag (decide (a.toInt < b.toInt))
  | .sgt => two f fun a b => flag (decide (b.toInt < a.toInt))
  | .eq => two f fun a b => flag (a == b)
  | .iszero => one f fun a => flag (a == 0)
  | .and => two f (· &&& ·)
  | .or => two f (· ||| ·)
  | .xor => two f (· ^^^ ·)
  | .not => one f (~~~ ·)
  | .byte => two f fun i x =>
    if i.toNat ≥ 32 then 0 else (x >>> (8 * (31 - i.toNat))) &&& 255
  | .shl => two f fun i x => if i.toNat < 256 then x <<< i.toNat else 0
  | .shr => two f fun i x => x >>> i.toNat
  | .sar => two f fun i x => x.sshiftRight i.toNat
  | .keccak256 => pop f.stack fun pos ys => pop ys fun len xs =>
    let (o, n) := Memory.range pos len
    next f (U256.ofBytes (Keccak.hash (f.memory.read o n)) :: xs)
      { f.toScene with memory := f.memory.touch o n }
  | .address => push f f.msg.self.toWord
  | .balance => one f fun a => (f.world.account (Address.ofWord a)).balance
  | .origin => push f f.msg.origin.toWord
  | .caller => push f f.msg.caller.toWord
  | .callvalue => push f f.msg.value
  | .calldataload => one f fun i =>
    if i.toNat ≥ f.msg.data.size then 0 else U256.ofBytes (ByteArray.slicePadded f.msg.data i.toNat 32)
  | .calldatasize => push f (BitVec.ofNat 256 f.msg.data.size)
  | .calldatacopy => copy f f.msg.data f.stack
  | .codesize => push f (BitVec.ofNat 256 f.msg.code.size)
  | .codecopy => copy f f.msg.code f.stack
  | .gasprice => push f f.msg.tx.gasPrice
  | .extcodesize => one f fun a => BitVec.ofNat 256 (f.world.account (Address.ofWord a)).code.size
  | .extcodecopy => pop f.stack fun a xs => copy f (f.world.account (Address.ofWord a)).code xs
  | .returndatasize => push f (BitVec.ofNat 256 f.returndata.size)
  | .returndatacopy => copy f f.returndata f.stack true
  | .extcodehash => one f fun a =>
    let acc := f.world.account (Address.ofWord a)
    if acc.nonce == 0 && acc.balance == 0 && acc.code.size == 0 then 0
    else U256.ofBytes (Keccak.hash acc.code)
  | .blockhash => one f (ancestor f.block)
  | .coinbase => push f f.block.coinbase.toWord
  | .timestamp => push f f.block.timestamp
  | .number => push f f.block.number
  | .prevrandao => push f f.block.prevrandao
  | .gaslimit => push f f.block.gasLimit
  | .chainid => push f f.block.chainId
  | .selfbalance => push f (f.world.account f.msg.self).balance
  | .basefee => push f f.block.basefee
  | .blobhash => one f fun i => f.msg.tx.blobHashes[i.toNat]?.getD 0
  | .blobbasefee => push f f.block.blobbasefee
  | .pop => pop f.stack fun _ xs => next f xs f.toScene
  | .mload => pop f.stack fun pos xs =>
    next f (U256.ofBytes (f.memory.read pos.toNat 32) :: xs)
      { f.toScene with memory := f.memory.touch pos.toNat 32 }
  | .mstore => pop f.stack fun pos ys => pop ys fun v xs =>
    next f xs { f.toScene with memory := f.memory.write pos.toNat v.toBytes }
  | .mstore8 => pop f.stack fun pos ys => pop ys fun v xs =>
    next f xs { f.toScene with memory := f.memory.write pos.toNat ⟨#[UInt8.ofNat v.toNat]⟩ }
  | .sload => one f fun k => (f.world.account f.msg.self).storage.getD k 0
  | .sstore => pop f.stack fun k ys => pop ys fun v xs =>
    let self := f.msg.self
    let old := f.world.account self
    let updated := { old with storage := old.storage.insert k v }
    write f <| next f xs { f.toScene with
      world := { f.world with accounts := f.world.accounts.insert self updated } }
  | .jump => pop f.stack fun target xs => jumpTo f target xs
  | .jumpi => pop f.stack fun target ys => pop ys fun cond xs =>
    if cond = 0 then .next { f with pc := f.pc + 1, stack := xs } else jumpTo f target xs
  | .pc => push f (BitVec.ofNat 256 f.pc)
  | .msize => push f (BitVec.ofNat 256 f.memory.bytes.size)
  | .gas => push f (BitVec.ofNat 256 gas)
  | .jumpdest => next f f.stack f.toScene
  | .tload => one f fun k => f.world.transient.getD (f.msg.self, k) 0
  | .tstore => pop f.stack fun k ys => pop ys fun v xs =>
    write f <| next f xs { f.toScene with
      world := { f.world with transient := f.world.transient.insert (f.msg.self, k) v } }
  | .mcopy => pop f.stack fun dst a => pop a fun src b => pop b fun len xs =>
    let (fromPos, n) := Memory.range src len
    let (toPos, _) := Memory.range dst len
    let mem := f.memory.touch fromPos n
    let copied := if len = 0 then f.memory else mem.write toPos (mem.read fromPos n)
    next f xs { f.toScene with memory := copied }
  | .push n value => push f value (1 + n.val)
  | .dup n => match f.stack[n.val]? with
    | none => fault .stackUnderflow
    | some x => push f x
  | .swap n => pop f.stack fun top xs =>
    match xs[n.val]? with
    | none => fault .stackUnderflow
    | some x => next f (x :: xs.set n.val top) f.toScene
  | .log n => emit f n.val
  | .create => pop f.stack fun v a => pop a fun pos b => pop b fun len xs =>
    create f v pos len none xs
  | .create2 => pop f.stack fun v a => pop a fun pos b => pop b fun len c => pop c fun salt xs =>
    create f v pos len (some salt) xs
  | .call => pop f.stack fun operand a => pop a fun to b => pop b fun v xs => message f operand to (.call v) xs
  | .callcode => pop f.stack fun operand a => pop a fun to b => pop b fun v xs => message f operand to (.code v) xs
  | .delegatecall => pop f.stack fun operand a => pop a fun to xs => message f operand to .delegate xs
  | .staticcall => pop f.stack fun operand a => pop a fun to xs => message f operand to .static xs
  | .«return» => viewBytes f fun data => .halt (.returned data)
  | .revert => viewBytes f fun data => .halt (.reverted data)
  | .invalid => fault .invalidInstruction
  | .selfdestruct => pop f.stack fun _ _ => fault .notModelled

end Omegyu.Evm.Prague.Semantics
