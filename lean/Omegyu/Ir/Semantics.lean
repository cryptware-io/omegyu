import Omegyu.Crypto.Keccak
import Omegyu.Evm.World
import Omegyu.Ir.Syntax
import Omegyu.Ir.Changes

/-!
# What intermediate code does

The meaning of `Code` is a function from the machine it starts in to how
the call ends.  A pass of the optimiser is correct when it keeps this
function, for every context and machine.

The machine is the EVM's without the stack and without gas: this
contract's storage, memory as a function of byte addresses, the cursor of
the heap, what the last call returned, its events and its ether, and the
EVM's world for the rest: which accounts exist, their code, and the other
accounts' ether, storage and events.  An ordinary call first
moves the ether it carries, as `World.transfer` does, and does not reach
the callee when the contract holds less; what the callee then does is a
function of the machine given with the context, so a law holds whatever
the other accounts are, and a callee with state of its own answers from
what the machine holds of it.

A join point and the next turn of a loop are functions too: what jumping
there does.  So are a procedure, of its arguments and of what yielding to
the code after an invocation does, and that code itself.  Code is then
run by recursion on its structure alone.

A context may guard cells of memory, the bytes `Emit` keeps its own words
in (`Cells`).  Each access of memory then checks the bytes it reads or
writes first, and touching a guarded byte ends the call (`.touched`).  In
the meaning of a call no cell is guarded; `Omegyu/Ir/Avoids.lean` says
what it is for code to leave them alone.
-/

namespace Omegyu.Ir

/-- Memory: a byte at every address. -/
abbrev Memory := Nat → UInt8

namespace Memory

/-- The bytes from an address. -/
def read (m : Memory) (offset size : Nat) : ByteArray :=
  ⟨Array.ofFn (n := size) fun i => m (offset + i.val)⟩

/-- Memory with bytes written from an address. -/
def write (m : Memory) (offset : Nat) (data : ByteArray) : Memory :=
  fun i => if offset ≤ i ∧ i < offset + data.size then data.data.getD (i - offset) 0 else m i

def loadWord (m : Memory) (offset : Nat) : U256 := U256.ofBytes (m.read offset 32)

def storeWord (m : Memory) (offset : Nat) (w : U256) : Memory := m.write offset w.toBytes

end Memory

/-- An event emitted. -/
structure Log where
  topics : List U256
  data : ByteArray
  deriving Inhabited

/-- What code can read and change besides its variables: the contract's
own account as its code keeps it, and the other accounts. -/
structure Machine where
  storage : U256 → U256 := fun _ => 0
  transient : U256 → U256 := fun _ => 0
  memory : Memory := fun _ => 0
  /-- Where the next allocation starts. -/
  heap : Nat := 0
  /-- What the last call returned. -/
  returned : ByteArray := .empty
  /-- The events the contract emitted, the latest first. -/
  logs : List Log := []
  /-- The ether the contract holds. -/
  balance : U256 := 0
  /-- The EVM's world for what is not the contract's own: which accounts
  exist and their code, and the other accounts' ether, storage, transient
  storage and events. The executable checker applies the net changes
  to the caller’s account before entering a child. -/
  world : Evm.World := {}
  /-- Finite differences from the world the last child left. -/
  writes : Changes := {}
  transientWrites : Changes := {}
  /-- Frame-local position during metered replay. -/
  childIndex : Nat := 0

namespace Machine

/-- Update the functional state and the corresponding finite difference. -/
def put (m : Machine) (r : Region) (k v : U256) : Machine :=
  match r with
  | .persistent =>
    { m with storage := fun i => if i = k then v else m.storage i
             writes := Changes.record m.writes k (m.storage k) v }
  | .transient =>
    { m with transient := fun i => if i = k then v else m.transient i
             transientWrites := Changes.record m.transientWrites k (m.transient k) v }

/-- Reconstruct the caller's current storage and balance before a child
runs. Old logs are unobservable. New logs are collected on return. -/
def snapshot (m : Machine) (self : Address) : Evm.World :=
  let own := { m.world.account self with balance := m.balance }
  let w := { m.world with accounts := m.world.accounts.insert self own }
  let w := Changes.applyTo m.writes (·.sload self) (·.sstore self) w
  Changes.applyTo m.transientWrites (·.tload self) (·.tstore self) w

/-- The ether an account holds, for the contract at `self`. -/
def holds (m : Machine) (self a : Address) : U256 :=
  if a = self then m.balance else (m.world.account a).balance

/-- The size of an account's code. -/
def codeSize (m : Machine) (a : Address) : Nat := (m.world.account a).code.size

/-- The machine with ether moved from the contract at `self` to an
account, as `World.transfer` moves it: the account then exists, even when
no ether moves; `none` when the contract holds less. -/
def pay (m : Machine) (self to : Address) (amount : U256) : Option Machine :=
  if m.balance < amount then none
  else if to = self then some m
  else some { m with balance := m.balance - amount, world := m.world.credit to amount }

/-- The callee can call back into the caller. Keep the resulting storage
and add just the caller's new events, newest first. -/
def resumed (self : Address) (paid : Machine) (start after : Evm.World) : Machine :=
  { paid with
    storage := after.sload self
    transient := after.tload self
    balance := (after.account self).balance
    logs := ((after.logs.toList.drop start.logs.size).filter (·.address == self)).reverse.map
      (fun l => ⟨l.topics, l.data⟩) ++ paid.logs
    writes := {}
    transientWrites := {}
    world := after }

end Machine

/-- How a call to another account ends, as the caller sees it. -/
inductive Answer where
  /-- It returned data, and the machine after it, in which the caller's
  own account may have changed, since the callee can call back. -/
  | returned (data : ByteArray) (after : Machine)
  /-- It reverted with data, or failed with none: nothing it did stays. -/
  | reverted (data : ByteArray)

/-- The request on the particular path that reached a capacity check. -/
inductive Demand where
  | allocation (heap bytes : Nat)
  | encoding (offset bytes : Nat)
  | minimum (bytes : Nat)
  | length (count : Nat)
  deriving DecidableEq, Repr

/-- Read the check's operands before converting the failure to revert data. -/
def Bound.demand (b : Bound) (p n : U256) : Demand :=
  match b with
  | .allocation => .allocation p.toNat n.toNat
  | .encoding => .encoding p.toNat n.toNat
  | .minimum bytes => .minimum bytes
  | .length => .length p.toNat

/-- A byte cursor must fit in 64 bits. Appending to an array of zero-width
elements still needs a representable count after incrementing it. -/
def Demand.Exceeds : Demand → Prop
  | .allocation p n | .encoding p n => 2 ^ 64 ≤ p + n
  | .minimum n => 2 ^ 64 ≤ n
  | .length n => 2 ^ 256 ≤ n + 1

/-- How a call ends. -/
inductive Outcome where
  | returned (data : ByteArray) (machine : Machine)
  | reverted (data : ByteArray)
  /-- A constructor ended: the runtime code is deployed. -/
  | deployed (machine : Machine)
  /-- An exceptional halt: return data read beyond its end. -/
  | failed
  /-- The init code exceeded the protocol limit. -/
  | initCodeSize
  /-- An access read or wrote a byte of the cells the context guards
  (`Context.cells`). -/
  | touched
  /-- A capacity check in lowered code. Its arithmetic justification is
  a separate obligation of lowering, independent of the panic bytes. -/
  | limited (request : Demand)

/-- Bytes of memory that code must leave alone: those from `lo` below `hi`.
`Emit` keeps there the count of bytes allocated and the variables it keeps
off the stack. -/
structure Cells where
  lo : Nat
  hi : Nat

/-- Whether an access of `size` bytes from `offset` touches guarded cells.
An access of no byte touches none. -/
def Cells.hit : Option Cells → (offset size : Nat) → Bool
  | none, _, _ => false
  | some g, offset, size => max offset g.lo < min (offset + size) g.hi

/-- The results of entering child frames. -/
structure Children where
  /-- What another account does with a call given its convention, the
  callee, the ether sent, the input, and the machine in which that ether
  has moved already. -/
  call : CallSpec → Address → U256 → ByteArray → Machine → Answer
  /-- Both creation instructions return the stack word, revert bytes
  and resumed machine. Even a failure may consume the creator's nonce. -/
  create : U256 → ByteArray → Option U256 → Machine → U256 × ByteArray × Machine

/-- The call that code runs in. -/
structure Context extends Children where
  address : Address
  caller : Address
  origin : Address
  tx : Evm.Transaction := {}
  callvalue : U256
  calldata : ByteArray
  /-- The running code, which a constructor's arguments follow. -/
  code : ByteArray := .empty
  codeEnd : Nat := 0
  block : Evm.Block
  /-- The cells of memory an access must not touch: none in the meaning of
  a call. -/
  cells : Option Cells := none

/-- What a call does to the caller: whether it succeeded, what it returned
and the machine after it. Static and delegated calls move no ether.  When the
contract holds less than it sends, the callee does not run and the call
fails with nothing returned; a call that reverts leaves the machine as it
was. -/
def Machine.called (m : Machine) (c : Context) (spec : CallSpec) (to : Address) (value : U256)
    (input : ByteArray) : Bool × ByteArray × Machine :=
  let kind := spec.kind
  let sent := if kind.noTransfer then 0 else value
  match if kind.noTransfer then some m else m.pay c.address to value with
  | none => (false, .empty, m)
  | some paid =>
    match c.call spec to sent input paid with
    | .returned output after => (true, output, after)
    | .reverted output => (false, output, m)

/-- A word that is 1 or 0. -/
def ofBool (b : Bool) : U256 := if b then 1 else 0

/-- `base ^ exponent` modulo `2 ^ 256`. -/
def power (base exponent : U256) : U256 := BitVec.ofNat 256 (base.toNat ^ exponent.toNat)

/-- The bytes of a buffer from an offset, zeros beyond its end. -/
def padded (bytes : ByteArray) (offset size : Nat) : ByteArray :=
  ⟨Array.ofFn (n := size) fun i => bytes.data.getD (offset + i.val) 0⟩

namespace Env

def eval (c : Context) : Env → U256
  | address => c.address.setWidth 256
  | caller => c.caller.setWidth 256
  | origin => c.origin.setWidth 256
  | callvalue => c.callvalue
  | calldatasize => BitVec.ofNat 256 c.calldata.size
  | timestamp => c.block.timestamp
  | number => c.block.number
  | chainid => c.block.chainId
  | coinbase => c.block.coinbase.setWidth 256
  | prevrandao => c.block.prevrandao
  | gaslimit => c.block.gasLimit
  | basefee => c.block.basefee
  | blobbasefee => c.block.blobbasefee
  | gasprice => c.tx.gasPrice
  | codesize => BitVec.ofNat 256 c.code.size
  | codeEnd => BitVec.ofNat 256 c.codeEnd

end Env

/-- A calldata offset is in bytes. Block heights are absolute and blob
indices start at zero. -/
def Input.eval (c : Context) (x : U256) : Input → U256
  | calldata =>
    if x.toNat ≥ c.calldata.size then 0 else U256.ofBytes (padded c.calldata x.toNat 32)
  | blockHash => c.block.hashAt x
  | blobHash => c.tx.blobHash x

def Op1.eval : Op1 → U256 → U256
  | iszero, x => ofBool (x == 0)
  | not, x => ~~~x

/-- A word whose low `index + 1` bytes are a number in two's complement,
extended to the whole word; the word itself from 31 on. -/
def signExtend (index value : U256) : U256 :=
  if index.toNat ≥ 31 then value
  else (value.setWidth (8 * (index.toNat + 1))).signExtend 256

def Op2.eval : Op2 → U256 → U256 → U256
  | sdiv, x, y => if y = 0 then 0 else x.sdiv y
  | smod, x, y => if y = 0 then 0 else x.srem y
  | slt, x, y => ofBool (x.slt y)
  | sgt, x, y => ofBool (y.slt x)
  | sar, shift, x => x.sshiftRight shift.toNat
  | signextend, index, x => signExtend index x
  | add, x, y => x + y
  | sub, x, y => x - y
  | mul, x, y => x * y
  | div, x, y => if y = 0 then 0 else x / y
  | mod, x, y => if y = 0 then 0 else x % y
  | exp, x, y => power x y
  | lt, x, y => ofBool (x < y)
  | gt, x, y => ofBool (y < x)
  | eq, x, y => ofBool (x == y)
  | and, x, y => x &&& y
  | or, x, y => x ||| y
  | xor, x, y => x ^^^ y
  | shl, shift, x => if shift.toNat < 256 then x <<< shift.toNat else 0
  | shr, shift, x => x >>> shift.toNat
  | byte, i, x => if i.toNat ≥ 32 then 0 else (x >>> (8 * (31 - i.toNat))) &&& 0xff

def Op3.eval : Op3 → U256 → U256 → U256 → U256
  | addmod, x, y, n => if n = 0 then 0 else BitVec.ofNat 256 ((x.toNat + y.toNat) % n.toNat)
  | mulmod, x, y, n => if n = 0 then 0 else BitVec.ofNat 256 (x.toNat * y.toNat % n.toNat)

/-- The values of the variables. -/
abbrev Vars := Var → U256

/-- The variables with one set. -/
def Vars.set (ρ : Vars) (v : Var) (w : U256) : Vars := fun u => if u = v then w else ρ u

/-- The variables with several set, in order; a name without a value is 0. -/
def Vars.bind (ρ : Vars) : List Var → List U256 → Vars
  | [], _ => ρ
  | v :: vs, ws => (ρ.set v (ws.headD 0)).bind vs ws.tail

namespace Expr

/-- The value of an expression. -/
def eval (c : Context) (ρ : Vars) : Expr → U256
  | lit w => w
  | var v => ρ v
  | env e => e.eval c
  | input source index => source.eval c (index.eval c ρ)
  | un op x => op.eval (x.eval c ρ)
  | bin op x y => op.eval (x.eval c ρ) (y.eval c ρ)
  | tern op x y z => op.eval (x.eval c ρ) (y.eval c ρ) (z.eval c ρ)

end Expr

/-- What a jump does: from its arguments and the machine, the outcome. -/
abbrev Target := List U256 → Machine → Outcome

/-- What invoking a procedure does: from its arguments, what yielding to
the code after the invocation does and the machine, the outcome. -/
abbrev Routine := List U256 → Target → Machine → Outcome

/-- What code runs in: its variables, the join points in scope, what
continuing the innermost loop does, the procedures in scope, and what
yielding does in a procedure's body. -/
structure Scope where
  vars : Vars := fun _ => 0
  joins : Join → Target := fun _ _ _ => .failed
  next : Target := fun _ _ => .failed
  procs : Proc → Routine := fun _ _ _ _ => .failed
  back : Target := fun _ _ => .failed

/-- Runs a loop: `turn` for each index below `n` from `i`, given what
continuing does, then `after` on the last state. -/
def turns (turn : U256 → List U256 → Target → Machine → Outcome) (after : Target) :
    (n i : Nat) → Target
  | 0, _, state, m => after state m
  | n + 1, i, state, m => turn (BitVec.ofNat 256 i) state (turns turn after n (i + 1)) m

/-- The data of Solidity's `Panic(code)`. -/
def panicData (code : Nat) : ByteArray :=
  ⟨#[0x4e, 0x48, 0x7b, 0x71]⟩ ++ U256.toBytes (BitVec.ofNat 256 code)

/-- Information needed to match a budget to the reached instruction.
A creation may consume a nonce even when it leaves the stack word zero. -/
inductive Attempt where
  | call (spec : CallSpec) (target : Address) (value : U256) (input : ByteArray)
  | create (value : U256) (init : ByteArray) (salt : Option U256)

namespace Code

/-- Ordinary execution resumes with the resulting machine. During replay,
a missing or mismatched grant aborts the comparison even if the contract
would have caught a child failure. -/
def run (c : Context) : Code → Scope → Machine →
    optParam (Machine → Attempt → Machine → Option Machine) (fun _ _ post => some post) → Outcome
  | let_ v e rest, s, m, resume => rest.run c { s with vars := s.vars.set v (e.eval c s.vars) } m resume
  | sload v region key rest, s, m, resume =>
    let k := key.eval c s.vars
    let w := match region with
      | .persistent => m.storage k
      | .transient => m.transient k
    rest.run c { s with vars := s.vars.set v w } m resume
  | sstore region key value rest, s, m, resume =>
    let k := key.eval c s.vars
    let w := value.eval c s.vars
    rest.run c s (m.put region k w) resume
  | mload v offset rest, s, m, resume =>
    if Cells.hit c.cells (offset.eval c s.vars).toNat 32 then .touched
    else
      rest.run c { s with vars := s.vars.set v (m.memory.loadWord (offset.eval c s.vars).toNat) } m resume
  | mstore offset value rest, s, m, resume =>
    if Cells.hit c.cells (offset.eval c s.vars).toNat 32 then .touched
    else
      rest.run c s
        { m with memory := m.memory.storeWord (offset.eval c s.vars).toNat (value.eval c s.vars) } resume
  | mstore8 offset value rest, s, m, resume =>
    if Cells.hit c.cells (offset.eval c s.vars).toNat 1 then .touched
    else
      let byte := UInt8.ofNat (value.eval c s.vars).toNat
      rest.run c s { m with memory := m.memory.write (offset.eval c s.vars).toNat ⟨#[byte]⟩ } resume
  | mcopy target source size rest, s, m, resume =>
    if Cells.hit c.cells (source.eval c s.vars).toNat (size.eval c s.vars).toNat ||
        Cells.hit c.cells (target.eval c s.vars).toNat (size.eval c s.vars).toNat then
      .touched
    else
      let data := m.memory.read (source.eval c s.vars).toNat (size.eval c s.vars).toNat
      rest.run c s { m with memory := m.memory.write (target.eval c s.vars).toNat data } resume
  | calldatacopy target source size rest, s, m, resume =>
    if Cells.hit c.cells (target.eval c s.vars).toNat (size.eval c s.vars).toNat then
      .touched
    else
      let data := padded c.calldata (source.eval c s.vars).toNat (size.eval c s.vars).toNat
      rest.run c s { m with memory := m.memory.write (target.eval c s.vars).toNat data } resume
  | codecopy target source size rest, s, m, resume =>
    if Cells.hit c.cells (target.eval c s.vars).toNat (size.eval c s.vars).toNat then
      .touched
    else
      let data := padded c.code (source.eval c s.vars).toNat (size.eval c s.vars).toNat
      rest.run c s { m with memory := m.memory.write (target.eval c s.vars).toNat data } resume
  | returndatacopy target source size rest, s, m, resume =>
    let from' := (source.eval c s.vars).toNat
    let n := (size.eval c s.vars).toNat
    if from' + n > m.returned.size then .failed
    else if Cells.hit c.cells (target.eval c s.vars).toNat n then .touched
    else
      rest.run c s
        { m with memory := m.memory.write (target.eval c s.vars).toNat (padded m.returned from' n) } resume
  | returndatasize v rest, s, m, resume =>
    rest.run c { s with vars := s.vars.set v (BitVec.ofNat 256 m.returned.size) } m resume
  | alloc v size rest, s, m, resume =>
    let n := (size.eval c s.vars).toNat
    rest.run c { s with vars := s.vars.set v (BitVec.ofNat 256 m.heap) }
      { m with heap := m.heap + (n + 31) / 32 * 32 } resume
  | keccak v offset size rest, s, m, resume =>
    if Cells.hit c.cells (offset.eval c s.vars).toNat (size.eval c s.vars).toNat then
      .touched
    else
      let data := m.memory.read (offset.eval c s.vars).toNat (size.eval c s.vars).toNat
      rest.run c { s with vars := s.vars.set v (U256.ofBytes (Keccak.hash data)) } m resume
  | log topics offset size rest, s, m, resume =>
    if Cells.hit c.cells (offset.eval c s.vars).toNat (size.eval c s.vars).toNat then
      .touched
    else
      let data := m.memory.read (offset.eval c s.vars).toNat (size.eval c s.vars).toNat
      rest.run c s { m with logs := ⟨topics.map (·.eval c s.vars), data⟩ :: m.logs } resume
  | call ok spec target value offset size out outSize rest, s, m, resume =>
    if Cells.hit c.cells (offset.eval c s.vars).toNat (size.eval c s.vars).toNat then
      .touched
    else
      let input := m.memory.read (offset.eval c s.vars).toNat (size.eval c s.vars).toNat
      let (succeeded, output, after) :=
        m.called c spec ((target.eval c s.vars).setWidth 160) (value.eval c s.vars) input
      let copied := output.extract 0 (min (outSize.eval c s.vars).toNat output.size)
      if Cells.hit c.cells (out.eval c s.vars).toNat copied.size then .touched
      else
        let sent := if spec.kind.noTransfer then 0 else value.eval c s.vars
        let attempt := Attempt.call spec ((target.eval c s.vars).setWidth 160) sent input
        match resume m attempt after with
        | none => .failed
        | some after =>
          rest.run c { s with vars := s.vars.set ok (ofBool succeeded) }
            { after with
              returned := output
              memory := m.memory.write (out.eval c s.vars).toNat copied
              heap := m.heap } resume
  | create v value offset size salt rest, s, m, resume =>
    let n := (size.eval c s.vars).toNat
    if n > 49152 then .initCodeSize
    else if Cells.hit c.cells (offset.eval c s.vars).toNat n then .touched
    else
      let init := m.memory.read (offset.eval c s.vars).toNat n
      let (word, data, after) :=
        c.create (value.eval c s.vars) init (salt.map (·.eval c s.vars)) m
      let attempt := Attempt.create (value.eval c s.vars) init (salt.map (·.eval c s.vars))
      match resume m attempt after with
      | none => .failed
      | some after =>
        rest.run c { s with vars := s.vars.set v word }
          { after with memory := m.memory, heap := m.heap, returned := data } resume
  | extcodesize v account rest, s, m, resume =>
    let size := m.codeSize ((account.eval c s.vars).setWidth 160)
    rest.run c { s with vars := s.vars.set v (BitVec.ofNat 256 size) } m resume
  | balance v account rest, s, m, resume =>
    let held := m.holds c.address ((account.eval c s.vars).setWidth 160)
    rest.run c { s with vars := s.vars.set v held } m resume
  | branch condition nonzero zero, s, m, resume =>
    if condition.eval c s.vars ≠ 0 then nonzero.run c s m resume else zero.run c s m resume
  | join j params body scope, s, m, resume =>
    let target : Target := fun args m => body.run c { s with vars := s.vars.bind params args } m resume
    scope.run c { s with joins := fun i => if i = j then target else s.joins i } m resume
  | jump j args, s, m, _ => s.joins j (args.map (·.eval c s.vars)) m
  | loop count index state init body after, s, m, resume =>
    turns
      (fun i values next m =>
        body.run c { s with vars := (s.vars.set index i).bind state values, next } m resume)
      (fun values m => after.run c { s with vars := s.vars.bind state values } m resume)
      (count.eval c s.vars).toNat 0 (init.map (·.eval c s.vars)) m
  | continue_ state, s, m, _ => s.next (state.map (·.eval c s.vars)) m
  | proc p params body scope, s, m, resume =>
    let routine : Routine := fun args back m =>
      body.run c { vars := Vars.bind (fun _ => 0) params args, procs := s.procs, back } m resume
    scope.run c { s with procs := fun q => if q = p then routine else s.procs q } m resume
  | invoke p args results rest, s, m, resume =>
    s.procs p (args.map (·.eval c s.vars))
      (fun values m => rest.run c { s with vars := s.vars.bind results values } m resume) m
  | yield results, s, m, _ => s.back (results.map (·.eval c s.vars)) m
  | stop, _, m, _ => .returned .empty m
  | ret offset size, s, m, _ =>
    if Cells.hit c.cells (offset.eval c s.vars).toNat (size.eval c s.vars).toNat then
      .touched
    else .returned (m.memory.read (offset.eval c s.vars).toNat (size.eval c s.vars).toNat) m
  | revert offset size, s, m, _ =>
    if Cells.hit c.cells (offset.eval c s.vars).toNat (size.eval c s.vars).toNat then
      .touched
    else .reverted (m.memory.read (offset.eval c s.vars).toNat (size.eval c s.vars).toNat)
  | panic code, _, _, _ => .reverted (panicData code)
  | limit b p n, s, _, _ => .limited (b.demand (p.eval c s.vars) (n.eval c s.vars))
  | bubble, _, m, _ => .reverted m.returned
  | deploy, _, m, _ => .deployed m

end Code
end Omegyu.Ir
