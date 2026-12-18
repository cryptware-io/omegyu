import Omegyu.Evm.Gas.Memory

/-!
# Prague instruction prices

A tariff describes which operands determine an instruction's price.
The arity is the machine's. An access changes the transaction journal,
which rolls back with the frame. The original world is read-only.
-/

namespace Omegyu.Evm

def Leaves (n : Nat) : Step → Prop
  | .next f => f.stack.length = n
  | .call sub => ∀ o w, (sub.resume o w).stack.length = n
  | .halt _ => True

namespace Gas

/-- An opcode's minimum charge and any variable part. An exceptional
halt consumes the unused budget as well. -/
inductive Tariff : Nat → Type where
  | fixed (cost : Nat) : Tariff n
  | exponent : Tariff 2
  | hash : Tariff 2
  | copy : Tariff 3
  | log (topics : Fin 5) : Tariff (topics.val + 2)
  | account : Tariff 1
  | externalCopy : Tariff 4
  | load : Tariff 1
  | store : Tariff 2
  | call (canCreate : Bool) : Tariff 7
  | forward : Tariff 6
  | create : Tariff 3
  | create2 : Tariff 4
  | destroy : Tariff 1

/-- Exhaustive over the Prague instruction set, including PUSH0. -/
def tariff : (op : Op) → Tariff op.takes
  | .stop | .return | .revert | .invalid => .fixed 0
  | .jumpdest => .fixed 1
  | .address | .origin | .caller | .callvalue | .calldatasize | .codesize | .gasprice
  | .returndatasize | .coinbase | .timestamp | .number | .prevrandao | .gaslimit
  | .chainid | .basefee | .blobbasefee | .pop | .pc | .msize | .gas => .fixed 2
  | .push n _ => .fixed (if n.val = 0 then 2 else 3)
  | .add | .sub | .lt | .gt | .slt | .sgt | .eq | .iszero | .and | .or | .xor | .not
  | .byte | .shl | .shr | .sar | .calldataload | .blobhash | .mload | .mstore
  | .mstore8 | .dup _ | .swap _ => .fixed 3
  | .mul | .div | .sdiv | .mod | .smod | .signextend | .selfbalance => .fixed 5
  | .addmod | .mulmod | .jump => .fixed 8
  | .jumpi => .fixed 10
  | .blockhash => .fixed 20
  | .tload | .tstore => .fixed 100
  | .exp => .exponent
  | .keccak256 => .hash
  | .calldatacopy | .codecopy | .returndatacopy | .mcopy => .copy
  | .log n => .log n
  | .balance | .extcodesize | .extcodehash => .account
  | .extcodecopy => .externalCopy
  | .sload => .load
  | .sstore => .store
  | .call => .call true
  | .callcode => .call false
  | .delegatecall | .staticcall => .forward
  | .create => .create
  | .create2 => .create2
  | .selfdestruct => .destroy

def Tariff.base : Tariff n → Nat
  | .fixed cost => cost
  | .exponent => 10
  | .hash => 30
  | .copy => 3
  | .log n => 375 + 375 * n.val
  | .account | .externalCopy | .load | .store | .call _ | .forward => 100
  | .create | .create2 => 32000
  | .destroy => 5000

/-- The part of the opcode cost known from the opcode alone. -/
def base (op : Op) : Nat := (tariff op).base

def depositPerByte : Nat := 200

/-- Account accesses and persistent keys have different warmth domains. -/
structure Journal where
  accounts : List Address := []
  slots : List (Address × U256) := []
  refund : Int := 0
  created : List Address := []
  deletions : List Address := []
  deriving Inhabited

def Journal.touch (j : Journal) (a : Address) : Journal :=
  if a ∈ j.accounts then j else { j with accounts := a :: j.accounts }

def Journal.touchSlot (j : Journal) (a : Address) (key : U256) : Journal :=
  if (a, key) ∈ j.slots then j else { j with slots := (a, key) :: j.slots }

/-- A fresh contract has zero original storage throughout this
transaction, including nested calls back into it. -/
def Journal.initial (j : Journal) (w : World) (a : Address) (key : U256) : U256 :=
  if a ∈ j.created then 0 else w.sload a key

/-- A stipend is charged as part of the value fee and handed to the
callee in addition to the capped request. -/
inductive Action where
  | plain
  | call (requested : Nat) (withValue : Bool)
  | create (endowment : U256)
  | destroy (beneficiary : Address)
  deriving DecidableEq, Repr

def Action.stipend : Action → Nat
  | .call _ true => 2300
  | _ => 0

/-- The extra cost stays in this frame. The stipend belongs to the child. -/
structure Variable where
  journal : Journal
  extra : Nat := 0
  action : Action := .plain
  minimum : Nat := 0

namespace Store

/-- Additional gas above a warm access. -/
def premium (original current value : U256) : Nat :=
  if original = current ∧ current ≠ value then
    if original = 0 then 19900 else 2800
  else 0

/-- A single frame can undo a refund earned by another frame. -/
def refund (original current value : U256) : Int :=
  if current = value then 0
  else
    let clear := if original = 0 then 0 else if current = 0 then -4800 else if value = 0 then 4800 else 0
    let reset := if original ≠ value then 0 else if original = 0 then 19900 else 2800
    clear + reset

end Store

def significantBytes (x : Nat) : Nat := if x = 0 then 0 else x.log2 / 8 + 1

def accountPremium (j : Journal) (a : Address) : Nat := if a ∈ j.accounts then 0 else 2500

def Journal.touchCode (j : Journal) (target : Address) (delegate : Option Address) : Journal :=
  let accessed := j.touch target
  match delegate with
  | none => accessed
  | some a => accessed.touch a

/-- The original address has already been warmed when the VM prices a
designator, including a designator that points back to its own address. -/
def delegationCharge (w : World) (j : Journal) (target : Address) : Nat :=
  match delegationTarget (w.account target).code with
  | none => 0
  | some a => 100 + accountPremium (j.touch target) a

def message (w : World) (j : Journal) (target : Address) (gas : Nat) (value : U256)
    (canCreate : Bool) : Variable :=
  let funding := if value = 0 then 0 else if canCreate && (w.account target).dead then 25000 else 0
  { journal := j.touchCode target (delegationTarget (w.account target).code)
    action := .call gas (value != 0)
    extra := accountPremium j target + delegationCharge w j target + funding + (if value = 0 then 0 else 6700) }

/-- The argument function cannot read beyond the operands consumed.
Its index is a natural with an explicit bound, so no index can wrap. -/
abbrev Args (n : Nat) := (i : Nat) → i < n → U256

def Tariff.variableCost (original : World) (f : Frame) (j : Journal) :
    {n : Nat} → Tariff n → Args n → Variable
  | _, .fixed _, _ => { journal := j }
  | _, .exponent, a => { journal := j, extra := 50 * significantBytes (a 1 (by decide)).toNat }
  | _, .hash, a => { journal := j, extra := 6 * words (a 1 (by decide)).toNat }
  | _, .copy, a => { journal := j, extra := 3 * words (a 2 (by decide)).toNat }
  | _, .log _, a => { journal := j, extra := 8 * (a 1 (by omega)).toNat }
  | _, .account, a =>
    let addr := Address.ofWord (a 0 (by decide))
    { journal := j.touch addr, extra := accountPremium j addr }
  | _, .externalCopy, a =>
    let addr := Address.ofWord (a 0 (by decide))
    { journal := j.touch addr, extra := accountPremium j addr + 3 * words (a 3 (by decide)).toNat }
  | _, .load, a =>
    let key := a 0 (by decide)
    { journal := j.touchSlot f.msg.self key
      extra := if (f.msg.self, key) ∈ j.slots then 0 else 2000 }
  | _, .store, a =>
    let addr := f.msg.self
    let key := a 0 (by decide)
    let value := a 1 (by decide)
    let initial := j.initial original addr key
    let current := f.world.sload addr key
    { journal := { j.touchSlot addr key with refund := j.refund + Store.refund initial current value }
      minimum := 2301
      extra := (if (addr, key) ∈ j.slots then 0 else 2100) + Store.premium initial current value }
  | _, .call canCreate, a =>
    message f.world j (Address.ofWord (a 1 (by decide))) (a 0 (by decide)).toNat
      (a 2 (by decide)) canCreate
  | _, .forward, a =>
    message f.world j (Address.ofWord (a 1 (by decide))) (a 0 (by decide)).toNat 0 false
  | _, .create, a =>
    { journal := j, extra := 2 * words (a 2 (by decide)).toNat, action := .create (a 0 (by decide)) }
  | _, .create2, a =>
    { journal := j, extra := 8 * words (a 2 (by decide)).toNat, action := .create (a 0 (by decide)) }
  | _, .destroy, a =>
    let addr := Address.ofWord (a 0 (by decide))
    let charge := (f.world.account addr).dead && (f.world.account f.msg.self).balance != 0
    { journal := j.touch addr, action := .destroy addr
      extra := (if addr ∈ j.accounts then 0 else 2600) + (if charge then 25000 else 0) }

/-- Everything an opcode needs from a revision. The evaluator supplies
exactly the stack positions admitted by the decoded instruction. -/
structure Instructions where
  decode : Decoder
  plan : Frame.Planner
  base : Op → Nat
  dynamic : (op : Op) → World → Frame → Journal → Args op.takes → Variable

def Instructions.prague : Instructions where
  decode := Op.decode
  plan := Op.plan
  base := Gas.base
  dynamic op w f j := (tariff op).variableCost w f j

def opcode (f : Frame) (i : Instructions := .prague) : Op := i.decode f.msg.code f.pc

abbrev Ready (f : Frame) (i : Instructions := .prague) := (opcode f i).takes ≤ f.stack.length

def variableCost (original : World) (j : Journal) (f : Frame) {i : Instructions}
    (h : Ready f i) : Variable :=
  i.dynamic (opcode f i) original f j fun k bound => f.stack[k]'(Nat.lt_of_lt_of_le bound h)

/-- A quote carries its instruction set through admission, memory
expansion and the transition. -/
structure Quote (original : World) (j : Journal) (f : Frame) (i : Instructions := .prague) where
  ready : Ready f i
  expansion : Memory.Expansion f.memory.bytes.size (f.requests i.decode i.plan)

namespace Quote

variable {w : World} {j : Journal} {f : Frame} {i : Instructions}

def terms (q : Quote w j f i) : Variable := variableCost w j f q.ready

def own (q : Quote w j f i) : Nat := i.base (opcode f i) + q.terms.extra + q.expansion.gas

def upfront (q : Quote w j f i) : Nat := q.own + q.terms.action.stipend

def required (q : Quote w j f i) : Nat := max q.upfront q.terms.minimum

end Quote

def quote (w : World) (j : Journal) (f : Frame) {i : Instructions} (h : Ready f i) : Quote w j f i :=
  ⟨h, Memory.quote f.memory.bytes.size (f.requests i.decode i.plan)⟩

end Gas
end Omegyu.Evm
