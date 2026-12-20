import Omegyu.Lang.CallGas
import Omegyu.Lang.Interface

/-!
# What a call can change

The state a contract's code runs in: its own account, and the accounts of
the others.

Storage is a function of abstract locations, a named root with the way
into its structures, not of the hashed slots the compiled contract uses.  Distinct
locations are distinct by construction here; `Omegyu/Logic/Layout.lean`
proves them distinct slots under a layout, as far as Keccak-256 separates.

What another account does when it is called is not part of the state: it is
an `Oracle`, given with the context of the call.  A law that holds for every
oracle holds whatever the other contracts are, including ones that call
back; `Omegyu/Lang/World.lean` builds the oracle that a set of contracts is.
-/

namespace Omegyu

/-- Storage that lasts, or that lasts one transaction. -/
inductive Region where
  | persistent
  | transient
  deriving DecidableEq, Repr, Inhabited

/-- A step of the way from a root into its structures: the words of a
mapping's key, a component of a product, an element of a list, or an
alternative of a sum.  A list's count and a sum's tag are at the
structure's own place. -/
inductive Step where
  | key (words : List U256)
  | fst
  | snd
  | item (index : U256)
  | alt (index : Nat)
  deriving Repr, Inhabited

/-- Equality of steps, with no cast outside its proofs.  The derived
instance casts along the proof that two keys are equal, which the kernel
reduces by comparing the keys' unevaluated terms, the context of the call
and its oracle included: a proof by `decide +kernel` of a run with calls
back then compares every level of the oracle's depth. -/
instance : DecidableEq Step
  | .key a, .key b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Step.key.inj e)
  | .item i, .item j =>
    if h : i = j then isTrue (h ▸ rfl) else isFalse fun e => h (Step.item.inj e)
  | .alt i, .alt j => if h : i = j then isTrue (h ▸ rfl) else isFalse fun e => h (Step.alt.inj e)
  | .fst, .fst | .snd, .snd => isTrue rfl
  | .key _, .fst | .key _, .snd | .key _, .item _ | .key _, .alt _
  | .fst, .key _ | .fst, .snd | .fst, .item _ | .fst, .alt _
  | .snd, .key _ | .snd, .fst | .snd, .item _ | .snd, .alt _
  | .item _, .key _ | .item _, .fst | .item _, .snd | .item _, .alt _
  | .alt _, .key _ | .alt _, .fst | .alt _, .snd | .alt _, .item _ => isFalse nofun

/-- A word of storage: a root, the way from it to a value, and the index of
the word in the value there. -/
structure Loc where
  root : String
  path : List Step
  offset : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The source retains an event's typed arguments. The wire log projects
the topics and data from these same values. -/
structure Emitted where
  event : EventDecl
  values : Values event.params
  deriving DecidableEq

instance : Inhabited Emitted := ⟨⟨default, Values.zero _⟩⟩

instance : Repr Emitted where
  reprPrec e prec := reprPrec (e.event, Values.words e.event.params e.values) prec

/-- What is asked of another account: a method, with the words of its
arguments, arbitrary calldata, or nothing when ether is sent alone. -/
inductive Request where
  | method (sig : Sig) (args : List U256)
  | ether
  | raw (data : List UInt8)
  deriving DecidableEq, Repr, Inhabited

/-- A call made to another account: what is asked, and the ether sent. -/
structure Interaction where
  target : Address
  value : U256 := 0
  request : Request
  deriving DecidableEq, Repr, Inhabited

/-- Init code includes the constructor's encoded arguments. A salt of
zero still selects CREATE2. -/
structure CreationRequest where
  value : U256
  init : List UInt8
  salt : Option U256 := none
  deriving DecidableEq, Repr, Inhabited

/-- A delegated frame executes foreign code without paying its address. -/
inductive CallRecord where
  | call (interaction : Interaction) (gas : CallGas := .all)
  | hasCode (target : Address)
  | staticCall (target : Address) (input : List UInt8) (gas : CallGas := .all)
  | delegate (target : Address) (input : List UInt8) (gas : CallGas := .all)
  | create (request : CreationRequest)
  deriving DecidableEq, Repr, Inhabited

/-- What an account keeps. -/
structure Account where
  /-- The nonce used to derive the next CREATE address. -/
  nonce : BitVec 64 := 0
  /-- Which init code installed this contract during execution. The
  world's catalogue interprets it. Absent while its constructor runs. -/
  created : Option ByteArray := none
  /-- The constructor's result, stored in code after its instructions. -/
  immutables : List U256 := []
  /-- The ether the account holds, in wei. -/
  balance : U256 := 0
  storage : Loc → U256 := fun _ => 0
  transient : Loc → U256 := fun _ => 0
  /-- The events emitted so far, the latest first. -/
  logs : List Emitted := []
  /-- The calls made to other accounts that could change state, the latest
  first. -/
  calls : List CallRecord := []
  deriving Inhabited

/-- What a call can change: the contract's own account and the others'.
`others` at the contract's own address is not read. -/
structure State extends Account where
  others : Address → Account := fun _ => {}
  /-- Position in the current frame's child budget sequence during replay.
  The cursor is local to the evaluator and never part of an account. -/
  childIndex : Nat := 0
  deriving Inhabited

/-- The optional gas schedule gives the grant and exhaustion status of
each child in execution order. It carries no returned data or effects. -/
inductive Schedule where
  | plain
  | metered (select : Nat → CallRecord → Option (Fin (2^256) × Bool × Schedule))

namespace Schedule

/-- Ignore the cursor in ordinary source semantics. During replay a
payment that fails before entry consumes no child record. -/
abbrev resume (schedule : Schedule) : State → U256 → State → State :=
  match schedule with
  | .plain => fun _ _ after => after
  | .metered _ => fun before payment after =>
    { after with childIndex := before.childIndex + (if before.balance < payment then 0 else 1) }

end Schedule

namespace State

def region (s : State) : Region → Loc → U256
  | .persistent => s.storage
  | .transient => s.transient

/-- The value at a place: the words from its offset 0, decoded. -/
def read (s : State) (r : Region) (root : String) (path : List Step) (τ : Ty) : τ.denote :=
  τ.decodeAt (fun i => s.region r ⟨root, path, i⟩) 0

/-- A memory with the given words written from offset 0 of a place. -/
def writeWords (mem : Loc → U256) (root : String) (path : List Step) (ws : List U256) :
    Loc → U256 :=
  fun l =>
    if l.root = root ∧ l.path = path then ws.getD l.offset (mem l) else mem l

/-- The state with a value written at a place. -/
def write (s : State) (r : Region) (root : String) (path : List Step) (τ : Ty)
    (v : τ.denote) : State :=
  match r with
  | .persistent => { s with storage := writeWords s.storage root path (τ.encode v) }
  | .transient => { s with transient := writeWords s.transient root path (τ.encode v) }

/-- The state with one more event emitted. -/
def log (s : State) (e : Emitted) : State := { s with logs := e :: s.logs }

/-- The state with one more call made. -/
def record (s : State) (i : CallRecord) : State := { s with calls := i :: s.calls }

/-- The account at an address, for the contract at `self`. -/
def account (s : State) (self a : Address) : Account :=
  if a = self then s.toAccount else s.others a

/-- The same accounts as the contract at `target` sees them, from the state
of the contract at `self`. -/
def enter (s : State) (self target : Address) : State :=
  { toAccount := s.account self target, others := s.account self }

/-- The ether an account holds, for the contract at `self`. -/
def holds (s : State) (self a : Address) : U256 := (s.account self a).balance

end State

/-- The facts of a call, the same throughout it. -/
structure Env extends Evm.Block where
  self : Address
  caller : Address
  origin : Address
  tx : Evm.Transaction := {}
  callvalue : U256 := 0
  timestamp := 0
  number := 0
  deriving Inhabited

/-- Information visible to the oracle for one outgoing call. A nested
call makes its own request, independent of the request of its parent. -/
structure Dispatch extends Env where
  gas : CallGas

instance : Coe Env Dispatch := ⟨fun env => ⟨env, .all⟩⟩

/-- Why a call failed. -/
inductive Failure where
  | error (e : ErrorDecl) (args : List U256)
  /-- Solidity's `Panic(code)`: `0x11` for arithmetic out of range, `0x12`
  for a zero divisor. -/
  | panic (code : Nat)
  /-- A refusal carries no data. It can occur before dispatch or when
  a static frame attempts a prohibited effect. -/
  | refused
  deriving DecidableEq, Repr, Inhabited

-- Results are compared, so that what a contract computes is decided.
deriving instance DecidableEq for Except

/-- The state with ether moved from the contract at `self` to an account.
Nothing moves when the amount is zero; the move fails, as a call does on
chain, when the contract holds less. -/
def State.pay (s : State) (self to : Address) (amount : U256) : Except Failure State :=
  if amount = 0 then .ok s
  else if s.balance < amount then .error .refused
  else if to = self then .ok s
  else
    .ok
      { s with
        balance := s.balance - amount
        others := fun a =>
          if a = to then { s.others a with balance := (s.others a).balance + amount }
          else s.others a }

/-- The state another account is asked from.  A static call asks from the
state as it is; any other call is recorded and moves the ether it carries
first, which fails when the contract holds less. -/
def State.calling (s : State) (static : Bool) (self : Address) (asked : Interaction)
    (gas : CallGas := .all) : Except Failure State :=
  if static then .ok s else (s.record (.call asked gas)).pay self asked.target asked.value

/-- The world outside the contract: what a call to another account does,
from the caller's facts and state, in which the ether the call carries has
moved already.  It fails with the callee's failure, or gives the words
returned and the state after the call, in which the caller's own account
may have changed, since the callee can call back. -/
structure Oracle where
  /-- Whether an account currently has nonempty runtime code. -/
  hasCode : Address → Account → Bool := fun _ _ => false
  respond : Dispatch → Interaction → State → Except Failure (List U256 × State) :=
    fun _ _ _ => .error .refused
  /-- A raw STATICCALL preserves the whole success or revert buffer.
  Returning a new state is impossible. -/
  staticCall : Dispatch → Address → List UInt8 → State → Bool × List UInt8 :=
    fun _ _ _ _ => (false, [])
  /-- The foreign implementation runs in the caller's account. Its
  storage effects are part of the caller's own implementation. -/
  delegate : Dispatch → Address → List UInt8 → State → Except Failure State :=
    fun _ _ _ _ => .error .refused
  /-- Creation returns the address or zero together with the resulting
  state. A failed attempt can advance the creator's nonce. -/
  create : Env → CreationRequest → State → Address × State := fun _ _ s => (0, s)
  deriving Inhabited

/-- The context of a call: its facts and the world it runs in. -/
structure Context extends Env where
  /-- Exact input of this frame, including any bytes ignored by ABI decoding. -/
  input : ByteArray := .empty
  /-- Words embedded in the executing code. During delegation these
  belong to the implementation, independently of the storage owner. -/
  immutables : List U256 := []
  oracle : Oracle := {}
  deriving Inhabited

end Omegyu
