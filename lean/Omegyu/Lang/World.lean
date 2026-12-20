import Omegyu.Lang.Call
import Omegyu.Evm.Creation

/-!
# Contracts computed together

A `World` holds direct installations and a catalogue of known constructor
inputs. Each created account records its installed image. The `oracle` is what their
calls to each other do: a call runs the callee's method in the callee's
account, with the same oracle one call deeper, so contracts call each other
and call back.  A `Chain` is a world with the accounts' states, on which
transactions are sent.

Everything here is a Lean function by structural recursion, so a scenario
is a term Lean evaluates: `#eval` runs it, and `decide` or `rfl` proves
what it computes, in the kernel.  The same scenario on compiled code is
`Omegyu.Check`'s business.

A call through a signature reaches the method with its name and parameter
types, which is what a selector hashes.  A call through a view signature
of a method that is not a view is refused here; on chain it fails only if
the method tries to write.

Ether moves before the code it is sent to runs: the caller's statement, or
the transaction, debits the sender and credits the recipient, and the
callee sees the amount as its call's value.  An account without code takes
ether sent alone and answers no method.
-/

namespace Omegyu

namespace Contract

/-- What a contract does with a call through a signature, given the words
of the arguments: the words returned and the state after, or the failure. -/
def answer (C : Contract) (sig : Sig) (args : List U256) (c : Context) (s : State)
    (static : Bool := false) (schedule : Schedule := .plain) :
    Except Failure (List U256 × State) :=
  match C.methods.find? sig.reaches with
  | none => .error .refused
  | some m =>
    if !m.payable && c.callvalue ≠ 0 then .error .refused
    else if sig.view && m.mutability ≠ .view then .error .refused
    else
      match Values.decode m.params args with
      | none => .error .refused
      | some values =>
        match m.call values {c with input := (Request.method sig args).data} s static schedule with
        | .ok (result, s') => .ok (Values.encode [m.result] (result, ()), s')
        | .error failure => .error failure

/-- What a contract does with what is asked of it: a method, raw
calldata or ether sent alone. -/
def respond (C : Contract) (static : Bool) (schedule : Schedule) (request : Request)
    (c : Context) (s : State) :
    Except Failure (List U256 × State) :=
  match request with
  | .method sig args => C.answer sig args c s static schedule
  | .ether => (C.accept c s static schedule).map fun s' => ([], s')
  | .raw data => C.dispatch c ⟨data.toArray⟩ s static schedule

end Contract

/-- What the contract at an address does with what is asked of it. -/
abbrev Behaviour := Bool → Schedule → Request → Context → State → Except Failure (List U256 × State)

/-- A linked fallback sees the whole request in calldata and returns
no data. Its body is an ordinary statement, subject to the same frame
laws as a dispatched method. -/
def Behaviour.fallback {ι : Operand} (body : Stmt Ty.denote ι .unit) : Behaviour :=
  fun static schedule request c s =>
    (body.run { c with input := request.data } s static schedule.resume).map fun r => ([], r.2)

/-- A DSL constructor paired with its dispatcher or an explicitly
linked fallback. The fallback reads what that constructor installs.
Agreement with deployed bytes is checked separately. -/
structure ContractImage where
  deploy : Context → State → Schedule → Except Failure State
  run : Behaviour
  contract : ∃ (C : Contract) (args : ByteArray),
    deploy = (fun ctx s schedule => C.deploy ctx args s schedule) ∧
      (run = C.respond ∨
        ∃ body : Stmt Ty.denote C.immutables .unit, run = Behaviour.fallback body)

def ContractImage.ofContract (C : Contract) (args : ByteArray) : ContractImage :=
  ⟨fun ctx s schedule => C.deploy ctx args s schedule, C.respond, C, args, rfl, .inl rfl⟩

def ContractImage.withFallback (C : Contract) (args : ByteArray)
    (body : Stmt Ty.denote C.immutables .unit) : ContractImage :=
  ⟨fun ctx s schedule => C.deploy ctx args s schedule, Behaviour.fallback body, C, args, rfl, .inr ⟨body, rfl⟩⟩

/-- The code installed directly on a chain and the meanings of known
init byte strings. The catalogue maps exact inputs, including arguments,
to the contract with the argument bytes bound to its constructor. -/
structure World where
  /-- Exact read-only byte replies supplied by the environment, including
  native precompiles. An empty account without a precompile returns no data. -/
  staticCall : Dispatch → Address → List UInt8 → State → Bool × List UInt8 :=
    fun env target input _ =>
      match env.tx.precompiles target with
      | none => (true, [])
      | some run => Evm.Native.inspect run input env.gas.budget
  code : Address → Option Behaviour := fun _ => none
  image : ByteArray → Option ContractImage := fun _ => none

/-- The constructor's code, including its arguments. -/
def CreationRequest.bytes (req : CreationRequest) : ByteArray := ⟨req.init.toArray⟩

/-- The address before the creator reserves a nonce. -/
def CreationRequest.target (req : CreationRequest) (self : Address) (nonce : BitVec 64) : Address :=
  Evm.Creation.address self nonce req.bytes req.salt

namespace World

/-- The world with a contract at an address. -/
def install (w : World) (a : Address) (run : Behaviour) : World :=
  { w with code := fun x => if x = a then some run else w.code x }

/-- Code installed by a successful constructor is visible in the
transaction's current state, including to a subsequent delegate call. -/
def lookup (w : World) (target : Address) (account : Account) : Option Behaviour :=
  match w.code target with
  | some b => some b
  | none => (account.created.bind w.image).map ContractImage.run

/-- A constructor starts in a fresh frame with the address's original
balance and its endowment. Its creator has already reserved the nonce. -/
def initial (reserved : State) (self target : Address) (value : U256) : State :=
  { nonce := 1
    balance := reserved.holds self target + value
    others := ({ reserved with balance := reserved.balance - value } : State).account self }

/-- Empty init code succeeds with no runtime. In a world of DSL contracts
unrecognised nonempty init code is modelled as a failed constructor. The
external agreement premise checks this choice for every reached request. -/
def construct (w : World) (ctx : Context) (init : ByteArray) (s : State)
    (schedule : Schedule := .plain) :
    Except Failure State :=
  if init.size = 0 then .ok s
  else match w.image init with
    | none => .error .refused
    | some image => do
      let after ← image.deploy ctx s schedule
      return { after with created := some init }

/-- Handle a creation after depth and init size checks. A collision or
failed constructor consumes the reserved nonce and restores the rest. -/
def create (w : World) (inner : Oracle) (env : Env) (req : CreationRequest) (s : State)
    (schedule : Schedule := .plain) (exhausted : Bool := false) :
    Address × State :=
  if s.nonce = -1 ∨ s.balance < req.value then (0, s)
  else
    let target := req.target env.self s.nonce
    let dest := s.account env.self target
    let reserved := { s with nonce := s.nonce + 1 }
    if exhausted || (w.code target).isSome || dest.nonce != 0 || dest.created.isSome then (0, reserved)
    else
      let ctx : Context :=
        { env with self := target, caller := env.self, callvalue := req.value, oracle := inner }
      match w.construct ctx req.bytes (initial reserved env.self target req.value) schedule with
      | .error _ => (0, reserved)
      | .ok after => (target, after.enter target env.self)

/-- What an account does with what is asked of it, in a context: its code
runs. A bytecode-free account may have a native implementation. It cannot
answer a typed method. -/
def run (w : World) (target : Address) (request : Request) (c : Context) (s : State)
    (budget : Option Nat := none) (static : Bool := false) (schedule : Schedule := .plain) :
    Except Failure (List U256 × State) :=
  match w.lookup target (s.account c.self target), request with
  | some run, _ =>
    run static schedule request { c with immutables := (s.account c.self target).immutables } s
  | none, .ether | none, .raw _ =>
    -- These call forms observe success, discarding the response bytes.
    let input := match request with | .raw data => data | _ => []
    if (c.tx.precompiles target).any (fun run => (run budget input).isNone)
    then .error .refused else .ok ([], s)
  | none, .method _ _ => .error .refused

/-- A static read of installed code returns the exact success or revert
buffer. Enter in static mode even if the selector names a writable method.
The inner oracle propagates the restriction through ordinary and delegated
calls. No child state escapes this frame. -/
def inspect (w : World) (inner : Oracle) (env : Dispatch) (target : Address)
    (input : List UInt8) (s : State) (schedule : Schedule := .plain) : Bool × List UInt8 :=
  let account := s.account env.self target
  match w.lookup target account with
  | none => w.staticCall env target input s
  | some run =>
    let ctx : Context :=
      { env with
        self := target, caller := env.self, callvalue := 0
        immutables := account.immutables, oracle := inner }
    match run true schedule (.raw input) ctx (s.enter env.self target) with
    | .ok (out, _) => (true, (wordBytes out).data.toList)
    | .error f => (false, f.data.data.toList)

/-- Dispatch a child under its own budget. Only a metered exhaustion
can replace source execution. An unrelated request has no evidence
of exhaustion and retains ordinary source semantics. -/
def child {α : Type} (schedule : Schedule) (s : State) (record : CallRecord)
    (failed : Unit → α) (run : Schedule → Option (Fin (2^256)) → State → α) : α :=
  match schedule with
  | .plain => run .plain none s
  | .metered select =>
    match select s.childIndex record with
    | some (gas, false, nested) => run nested (some gas) { s with childIndex := 0 }
    | some (_, true, _) => failed ()
    | none => run .plain none s

/-- What calls between the accounts of a world do, to a depth of calls;
beyond it a call fails. Build each child oracle only when entered.
Eagerly constructing both modes branches twice at every depth. -/
def oracle (w : World) : Nat → optParam Bool false → optParam Schedule .plain → Oracle
  | 0, _, _ => { hasCode := fun a acc => (w.lookup a acc).isSome }
  | depth + 1, static, schedule =>
    { hasCode := fun a acc => (w.lookup a acc).isSome
      respond := fun env asked s =>
        child schedule s (.call asked env.gas) (fun _ => .error .refused) fun nested grant start =>
          let inner : Context :=
            { env with
              self := asked.target, caller := env.self, callvalue := asked.value
              oracle := w.oracle depth static nested }
          match w.run asked.target asked.request inner (start.enter env.self asked.target)
              ((grant.map Fin.val).or (env.gas.budget asked.value)) static nested with
          | .ok (out, s') => .ok (out, s'.enter asked.target env.self)
          | .error failure => .error failure
      staticCall := fun env target input s =>
        child schedule s (.staticCall target input env.gas) (fun _ => (false, [])) fun nested grant start =>
          let gas := match grant with
            | none => env.gas
            | some g => CallGas.request g.val g.isLt
          w.inspect (w.oracle depth true nested) {env with gas} target input start nested
      delegate := fun env target data s =>
        child schedule s (.delegate target data env.gas) (fun _ => .error .refused) fun nested grant start =>
          (w.run target (.raw data) { env with oracle := w.oracle depth static nested } start
            ((grant.map Fin.val).or env.gas.budget) static nested).map Prod.snd
      create := fun env req s =>
        child schedule s (.create req) (fun _ => w.create {} env req s .plain true) fun nested _ start =>
          w.create (w.oracle depth static nested) env req start nested }

end World

/-- A world and the state of its accounts, between transactions. -/
structure Chain extends Evm.Block where
  world : World := {}
  accounts : Address → Account := fun _ => {}
  timestamp := 0
  number := 0
  /-- How deep calls may nest; the EVM's limit. -/
  depth : Nat := 1024

namespace Chain

/-- The accounts as the contract at an address sees them. -/
def state (ch : Chain) (a : Address) : State := { toAccount := ch.accounts a, others := ch.accounts }

/-- The context of a transaction from an account to a contract. -/
def context (ch : Chain) (sender target : Address) (value : U256 := 0)
    (tx : Evm.Transaction := {}) (schedule : Schedule := .plain) : Context :=
  { self := target, caller := sender, origin := sender, callvalue := value
    toBlock := ch.toBlock, tx
    oracle := ch.world.oracle ch.depth false schedule }

/-- The chain after a transaction that left the contract at an address in a
state: every account as that state has it, transient storage cleared. -/
def settle (ch : Chain) (a : Address) (s : State) : Chain :=
  { ch with accounts := fun x => { s.account a x with transient := fun _ => 0 } }

/-- The chain with ether given to an account, as a test sets one up. -/
def fund (ch : Chain) (a : Address) (amount : U256) : Chain :=
  { ch with
    accounts := fun x =>
      if x = a then { ch.accounts x with balance := (ch.accounts x).balance + amount }
      else ch.accounts x }

/-- The ether an account holds. -/
def balance (ch : Chain) (a : Address) : U256 := (ch.accounts a).balance

/-- The accounts as the recipient of a transaction sees them once the
ether it carries has moved; the transaction fails when the sender holds
less. -/
def funded (ch : Chain) (sender target : Address) (value : U256) : Except Failure State :=
  match (ch.state sender).pay sender target value with
  | .ok paid => .ok (paid.enter sender target)
  | .error failure => .error failure

/-- A transaction: what an account asks of another, with the ether it
sends. -/
def transact (ch : Chain) (sender target : Address) (request : Request) (value : U256 := 0)
    (tx : Evm.Transaction := {}) (schedule : Schedule := .plain) :
    Except Failure (List U256 × Chain) :=
  match ch.funded sender target value with
  | .error failure => .error failure
  | .ok s =>
    match ch.world.run target request (ch.context sender target value tx schedule) s
        (schedule := schedule) with
    | .ok (out, s') => .ok (out, ch.settle target s')
    | .error failure => .error failure

/-- A transaction that calls through a signature, with the words of the
arguments. -/
def send (ch : Chain) (sender target : Address) (sig : Sig) (args : List U256)
    (value : U256 := 0) (tx : Evm.Transaction := {}) : Except Failure (List U256 × Chain) :=
  ch.transact sender target (.method sig args) value tx

/-- A transaction that sends ether alone. -/
def pay (ch : Chain) (sender target : Address) (value : U256)
    (tx : Evm.Transaction := {}) : Except Failure Chain :=
  (ch.transact sender target .ether value tx).map (·.2)

/-- A transaction with typed arguments and result. -/
def call (ch : Chain) (sender target : Address) (sig : Sig) (args : Values sig.params)
    (value : U256 := 0) (tx : Evm.Transaction := {}) : Except Failure (sig.result.denote × Chain) :=
  match ch.send sender target sig (Values.encode sig.params args) value tx with
  | .ok (out, ch') =>
    match received sig.result out with
    | .ok result => .ok (result, ch')
    | .error failure => .error failure
  | .error failure => .error failure

/-- The chain after a transaction that changes it, when it returns. -/
def exec (ch : Chain) (sender target : Address) (sig : Sig) (args : Values sig.params)
    (value : U256 := 0) (tx : Evm.Transaction := {}) : Except Failure Chain :=
  (ch.call sender target sig args value tx).map (·.2)

/-- The chain with a contract deployed at an address by an account, which
may send ether to a payable constructor. -/
def deploy (ch : Chain) (C : Contract) (address sender : Address)
    (args : Values C.ctorParams) (value : U256 := 0) (tx : Evm.Transaction := {}) :
    Except Failure Chain :=
  if (!C.ctorPayable && value ≠ 0) ∨ (ch.world.code address).isSome ∨
      (ch.accounts address).nonce ≠ 0 ∨ (ch.accounts address).created.isSome then .error .refused
  else
    match ch.funded sender address value with
    | .error failure => .error failure
    | .ok s =>
      match (Fn.apply C.ctor args).indexed.run (ch.context sender address value tx)
          { balance := s.balance, nonce := 1, others := s.others } with
      | .ok (result, s') =>
        .ok { ch.settle address (C.finish result s') with
          world := ch.world.install address C.respond }
      | .error failure => .error failure

/-- The value at a place of a contract's storage. -/
def get (ch : Chain) (a : Address) (p : Place (.value τ)) : τ.denote := (ch.state a).get p

end Chain
end Omegyu
