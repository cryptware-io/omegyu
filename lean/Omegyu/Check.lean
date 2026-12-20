import Omegyu.Check.Meter
import Omegyu.Compile.Contract
import Omegyu.Compile.Emit.Spec
import Omegyu.Data.Hex
import Omegyu.Evm.Creation
import Omegyu.Evm.Machine
import Omegyu.Lang.World
import Omegyu.Logic.Layout

/-!
# Compiled code against its meaning

Runs a contract twice, call by call: its compiled code on the EVM of
`Omegyu.Evm.Machine`, and its meaning, `Contract.call`, on the storage model.
A call checks when both end the same way: the same data returned, the same
logs and the same ether held, or a revert with the same data.

Contracts deployed together (`Net`) are run a third time: the target's
intermediate code, as the optimiser leaves it, by `Ir.Code.run`, whose
machine holds the machine's world for the other accounts and whose calls
run the callees' compiled code on the machine.  Then what every other
contract of the net holds after the call is compared too. The bytes from
scratch to heap are guarded (`Ir.Avoids`) for the emitter's words.

This is a test of the compiler on the calls it is given, not a proof.
-/

namespace Omegyu.Check

open Omegyu.Evm

/-- A contract deployed on both sides. -/
structure Deployed where
  /-- What a call means: `Contract.call` of the contract. -/
  meaning : Context → ByteArray → State → Except Failure (ByteArray × State)
  address : Address
  code : ByteArray
  world : Evm.World
  state : State
  block : Block := {}

/-- How a call ended, as its caller sees it. -/
inductive Ended where
  | returned (data : ByteArray)
  | reverted (data : ByteArray)
  deriving BEq

instance : ToString Ended where
  toString
    | .returned data => s!"returned {Hex.encode data}"
    | .reverted data => s!"reverted {Hex.encode data}"

/-- The steps a call may take on the machine. -/
def fuel : Nat := 1000000

/-- The context of a call to a contract checked alone: the other accounts
have no code, so they accept raw calls and ether but answer no method. -/
def context (block : Block) (self caller : Address) (value : U256)
    (tx : Transaction := {}) : Context :=
  { self, caller, origin := caller, callvalue := value, toBlock := block, tx
    oracle := ({} : Omegyu.World).oracle 1024 }

/-- The logs a model state's events are, the earliest first. -/
def modelLogs (address : Address) (events : List Emitted) : List (Address × List U256 × ByteArray) :=
  events.reverse.map fun e => (address, e.topics, e.data)

def machineLogs (logs : Array Log) : List (Address × List U256 × ByteArray) :=
  logs.toList.map fun l => (l.address, l.topics, l.data)

/-- The model's state with ether given to the contract from outside it. -/
def credited (s : State) (amount : U256) : State := { s with balance := s.balance + amount }

/-- Fails unless an account holds the same ether on both sides. -/
def sameEther (what : String) (a : Address) (machine model : U256) : Except String Unit :=
  unless machine == model do
    throw s!"{what}: the account {a.toNat} holds {machine.toNat} wei, expected {model.toNat}"

/-- Deploys a contract on both sides, which must agree.  The ether sent
comes from outside the two worlds. -/
def deploy (contract : Contract) (deployer address : Address) (args : ByteArray := .empty)
    (value : U256 := 0) (block : Block := {}) (tx : Transaction := {}) : Except String Deployed := do
  let compiled ← Compile.compile contract
  let message : Message :=
    { self := address, code := compiled.creation ++ args, caller := deployer,
      origin := deployer, value, tx }
  let initial := (({} : Evm.World).credit address value).newborn address
  let machine := execute fuel block message initial
  let model := contract.deploy (context block address deployer value tx) args (credited { nonce := 1 } value)
  match machine.outcome, model with
  | .returned code, .ok state =>
    if code != compiled.runtime ++ wordBytes state.immutables then throw "wrong deployed image"
    if machineLogs machine.world.logs != modelLogs address state.logs then
      throw "deployment: the logs differ"
    let account := machine.world.account address
    sameEther "deployment" address account.balance state.balance
    let world := machine.world.installCode address code
    return { meaning := contract.call, address, code, world, state, block }
  | .reverted data, .error failure =>
    if data != failure.data then
      throw s!"deployment: reverted {Hex.encode data}, expected {Hex.encode failure.data}"
    throw s!"deployment reverted on both sides with {Hex.encode data}"
  | .returned _, .error failure =>
    throw s!"deployment: the code deployed, expected a revert with {Hex.encode failure.data}"
  | .reverted data, .ok _ => throw s!"deployment: reverted {Hex.encode data}, expected success"
  | .failed reason, _ => throw s!"deployment: the machine failed: {reason}"

/-- Calls the contract on both sides, which must agree; the contract after
the call and how the call ended.  The ether sent comes from outside the two
worlds; what the contract and the caller hold after the call is compared. -/
def call (d : Deployed) (caller : Address) (data : ByteArray) (value : U256 := 0)
    (tx : Transaction := {}) : Except String (Deployed × Ended) := do
  let message : Message :=
    { self := d.address, code := d.code, caller, origin := caller, value, data, tx }
  let machine := execute fuel d.block message (d.world.credit d.address value)
  let model :=
    d.meaning { (context d.block d.address caller value tx) with immutables := d.state.immutables }
      data (credited d.state value)
  let shown := Hex.encode data
  match machine.outcome, model with
  | .returned out, .ok (expected, state) =>
    if out != expected then
      throw s!"call {shown}: returned {Hex.encode out}, expected {Hex.encode expected}"
    if machineLogs machine.world.logs != modelLogs d.address state.logs then
      throw s!"call {shown}: the logs differ"
    for a in [d.address, caller] do
      sameEther s!"call {shown}" a (machine.world.account a).balance (state.holds d.address a)
    return ({ d with world := machine.world, state }, .returned out)
  | .reverted out, .error failure =>
    if out != failure.data then
      throw s!"call {shown}: reverted {Hex.encode out}, expected {Hex.encode failure.data}"
    return (d, .reverted out)
  | .returned out, .error failure =>
    throw s!"call {shown}: returned {Hex.encode out}, expected a revert with {Hex.encode failure.data}"
  | .reverted out, .ok (expected, _) =>
    throw s!"call {shown}: reverted {Hex.encode out}, expected {Hex.encode expected}"
  | .failed reason, _ => throw s!"call {shown}: the machine failed: {reason}"

/-- The data of a call of a method with the given argument words. -/
def calldata (name : String) (params : List Ty) (args : List U256) : ByteArray :=
  selectorBytes name params ++ wordBytes args

/-! ## Several contracts -/

/-- A contract deployed in a net, with its intermediate code as the
compiler optimises it and where that code's heap starts: after its scratch
and the cell `Emit` keeps the bytes allocated in. -/
structure Program where
  address : Address
  /-- The words of storage compared after each call, with their slots
  (`fixedLocs`). -/
  locs : List (Loc × U256)
  code : Ir.Code
  heap : Nat
  /-- The bytes from the end of the scratch to the heap, which the code
  must leave alone (`Ir.Avoids`). -/
  cells : Ir.Cells

/-- The words of storage at the places of a contract's persistent roots
that hold a value, or a product of such places: no mapping, list or sum on
the way; with their slots. -/
def fixedLocs (C : Contract) : List (Loc × U256) :=
  let hash ws := U256.ofBytes (Keccak.hash (wordBytes ws))
  C.layout.placed.flatMap fun p =>
    if p.decl.region = .persistent then
      (fixed p.decl.shape []).flatMap fun (path, n) =>
        (List.range n).map fun i => (⟨p.decl.name, path, i⟩, p.slot hash path i)
    else []
where
  fixed : Shape → List Step → List (List Step × Nat)
    | .value τ, path => [(path, τ.size)]
    | .prod a b, path => fixed a (path ++ [.fst]) ++ fixed b (path ++ [.snd])
    | _, _ => []

/-- Lower once per contract, even if several children run its code. -/
def Program.ofContract (C : Contract) (share : Bool := true) : Except String (Address → Program) := do
  let (program, scratch) ← Compile.lowered (Compile.slots C) (Compile.runtime C) share
  let frame := 32 * ((scratch + 31) / 32)
  let heap := frame + 32
  let locs := fixedLocs C
  return fun a => ⟨a, locs, program, heap, ⟨frame, heap⟩⟩

/-- Contracts deployed on both sides, which call each other: their
compiled code in one machine world, their meaning in one `Chain`. -/
structure Net where
  chain : Chain := {}
  world : Evm.World := {}
  /-- The contracts deployed. -/
  addresses : List Address := []
  /-- The accounts given ether, whose holdings are compared too. -/
  holders : List Address := []
  /-- The contracts deployed, with their intermediate code. -/
  programs : List Program := []
  /-- Expected runtime and IR for each registered creation input. -/
  prepared : ByteArray → Option (ByteArray × (Address → Program)) := fun _ => none

namespace Net

/-- A net in a block. -/
def new (block : Block := {}) : Net :=
  { chain := { toBlock := block } }

/-- The net with ether given to an account on both sides. -/
def fund (net : Net) (a : Address) (amount : U256) : Net :=
  { net with
    chain := net.chain.fund a amount, world := net.world.credit a amount
    holders := a :: net.holders }

/-- Register an exact creation input, including its arguments, with
its source, IR and expected runtime. A conflicting registration fails. -/
def prepareImage (net : Net) (init : ByteArray) (image : ContractImage) (runtime : ByteArray)
    (program : Address → Program) : Except String Net := do
  if let some (known, _) := net.prepared init then
    unless known == runtime do throw "conflicting constructor image"
    return net
  let w := net.chain.world
  let world := { w with image := fun bytes =>
    if bytes == init then some image else w.image bytes }
  return { net with
    chain := { net.chain with world }
    prepared := fun bytes => if bytes == init then some (runtime, program)
      else net.prepared bytes }

/-- Supply a factory with a compiled constructor and its arguments.
The same bytes select the contract in the source world. -/
def prepare (net : Net) (C : Contract) (args : Values C.ctorParams)
    (share : Bool := true) : Except String (Net × ByteArray) := do
  let compiled ← Compile.compile C share
  let data := wordBytes (Values.encode C.ctorParams args)
  let init := compiled.creation ++ data
  if (net.prepared init).isSome then return (net, init)
  let program ← Program.ofContract C share
  let net ← net.prepareImage init (ContractImage.ofContract C data) compiled.runtime program
  return (net, init)

/-- Find the children installed during a transaction, including children
of constructors. Compare their runtime and check their IR on later calls. -/
def track (net : Net) (chain : Chain) (world : Evm.World) : Except String Net := do
  let mut tracked := net
  for (a, account) in world.accounts.toList do
    let source := chain.accounts a
    unless account.nonce == source.nonce do
      throw s!"nonce of {a.toNat} is {account.nonce.toNat}, expected {source.nonce.toNat}"
    if tracked.addresses.contains a then continue
    if let some init := source.created then
      let some (runtime, program) := net.prepared init
        | throw s!"unregistered constructor at {a.toNat}"
      unless account.code == runtime ++ wordBytes source.immutables do
        throw s!"unexpected runtime at {a.toNat}"
      tracked := { tracked with
        addresses := a :: tracked.addresses, programs := program a :: tracked.programs }
    else if !account.code.isEmpty then
      throw s!"unexpected code at {a.toNat}"
    else if account.nonce != 0 then
      tracked := { tracked with addresses := a :: tracked.addresses }
  return tracked

/-- Fails unless every contract's events, and the ether every contract and
funded account holds, are the same on both sides. -/
def agree (net : Net) (what : String) : Except String Unit := do
  let machine := machineLogs net.world.logs
  for address in net.addresses do
    if machine.filter (·.1 == address) != modelLogs address (net.chain.accounts address).logs then
      throw s!"{what}: the logs of {address.toNat} differ"
  for a in net.addresses ++ net.holders do
    sameEther what a (net.world.account a).balance (net.chain.balance a)

/-- The machine's world between transactions: transient storage cleared. -/
def settled (world : Evm.World) : Evm.World := { world with transient := {} }

/-- Both checking modes execute child code from the intermediate machine's
snapshot. The metered mode also supplies the child's actual entry journal. -/
private def invoke (net : Net) (msg : Message) (world : Evm.World) (budget : Option Nat)
    (replay : Option Meter.Replay) (index : Nat) :
    Option (Outcome × Evm.World) :=
  match replay with
  | some r => r.run index msg world
  | none =>
    let run _ := Frame.run .machine fuel 1 world (.enter net.chain.toBlock msg world)
    (Evm.answer budget 0 msg world run).toOption

/-- Run the selected bytecode with the caller's current storage visible
to callbacks and delegated code. Payments have already moved. -/
def answer (net : Net) (parent : Message) (spec : Ir.CallSpec) (to : Address)
    (value : U256) (input : ByteArray) (m : Ir.Machine)
    (replay : Option Meter.Replay := none) : Ir.Answer :=
  let world := m.snapshot parent.self
  let msg := Compile.Emit.calleeMessage parent world spec.kind to value input
  match net.invoke msg world (spec.gas.budget value) replay m.childIndex with
  | some (.returned output, after) =>
    .returned output (Ir.Machine.resumed parent.self m world after)
  | some (.reverted output, _) => .reverted output
  | _ => .reverted .empty

/-- A constructor can consume a nonce even if it returns no address.
Use the same frame limits as the checker uses for nested message calls. -/
def create (net : Net) (parent : Message) (value : U256) (init : ByteArray)
    (salt : Option U256) (m : Ir.Machine) (replay : Option Meter.Replay := none) :
    U256 × ByteArray × Ir.Machine :=
  let world := m.snapshot parent.self
  match Effect.create parent { world } value init salt with
  | .invoke child initial resume =>
    match net.invoke child initial none replay m.childIndex with
    | some (outcome, after) =>
      let (word, scene) := resume outcome after
      (word, scene.returndata, m.resumed parent.self world scene.world)
    | none => (0, .empty, m)
  | _ => (0, .empty, m)

/-- What the intermediate code of a contract of the net does with a call,
from the machine's world once the ether sent has moved (`world`), with the
target's events as the meaning holds them (`funded`) and the emitter's
cells guarded. -/
def intermediate (net : Net) (p : Program) (sender : Address) (data : ByteArray)
    (value : U256) (funded : State) (world : Evm.World) (tx : Transaction := {})
    (replay : Option Meter.Replay := none) : Ir.Outcome :=
  let code := (world.account p.address).code
  let parent : Message := { self := p.address, code, caller := sender, origin := sender, value, data, tx }
  let context : Ir.Context :=
    { address := p.address, caller := sender, origin := sender, tx, callvalue := value
      calldata := data, code, codeEnd := code.size - 32 * funded.immutables.length
      block := net.chain.toBlock
      call := fun spec to sent input m => net.answer parent spec to sent input m replay
      create := fun v init salt m => net.create parent v init salt m replay
      cells := some p.cells }
  let machine : Ir.Machine :=
    { storage := world.sload p.address, heap := p.heap
      logs := funded.logs.map fun e => ⟨e.topics, e.data⟩
      balance := (world.account p.address).balance, world }
  match replay with
  | none => p.code.run context {} machine
  | some r =>
    match p.code.run context {} machine (r.resume parent) with
    | .returned data m =>
      if m.childIndex = r.children.size then .returned data m else .failed
    | other => other

/-- Fails unless the intermediate code of the target ended as the meaning
and the machine did: the data, the target's events and ether, its storage
where the machine's world holds a word, and the ether, events and fixed
storage of every other account of the net. -/
def agreeIr (net : Net) (what : String) (target : Address) (outcome : Ir.Outcome)
    (model : Except Failure (List U256 × Chain)) (world : Evm.World) : Except String Unit := do
  let what := s!"{what}, intermediate code"
  match outcome, model with
  | .reverted out, _ =>
    match model with
    | .error failure =>
      unless out == failure.data do
        throw s!"{what}: reverted {Hex.encode out}, expected {Hex.encode failure.data}"
    | .ok _ => throw s!"{what}: reverted {Hex.encode out}, expected success"
  | .returned out m, .ok (expected, chain) =>
    unless out == wordBytes expected do
      throw s!"{what}: returned {Hex.encode out}, expected {Hex.encode (wordBytes expected)}"
    let logs := (chain.accounts target).logs.map fun e => (e.topics, e.data)
    unless m.logs.map (fun l => (l.topics, l.data)) == logs do
      throw s!"{what}: the events differ"
    sameEther what target m.balance (chain.balance target)
    for a in net.addresses do
      unless (m.world.account a).nonce == (chain.accounts a).nonce do
        throw s!"{what}: nonce of {a.toNat} differs"
      unless (m.world.account a).code == (world.account a).code do
        throw s!"{what}: runtime at {a.toNat} differs"
    for (key, word) in (world.account target).storage.toList do
      unless m.storage key == word do
        throw s!"{what}: slot {key.toNat} holds {(m.storage key).toNat}, the machine's {word.toNat}"
    for a in net.addresses ++ net.holders do
      if a != target then
        let account := chain.accounts a
        sameEther what a (m.world.account a).balance account.balance
        unless (machineLogs m.world.logs).filter (·.1 == a) == modelLogs a account.logs do
          throw s!"{what}: the events of {a.toNat} differ"
        for p in net.programs do
          if p.address == a then
            for (loc, slot) in p.locs do
              let held := m.world.sload a slot
              unless held == account.storage loc do
                throw s!"{what}: {loc.root} of {a.toNat} holds {held.toNat}"
  | .returned _ _, .error failure =>
    throw s!"{what}: returned, expected a revert with {Hex.encode failure.data}"
  | .deployed _, _ => throw s!"{what}: deployed code"
  | .failed, _ => throw s!"{what}: failed"
  | .initCodeSize, _ => throw s!"{what}: oversized init code"
  | .limited request, _ => throw s!"{what}: exceeded capacity at {repr request}"
  | .touched, _ => throw s!"{what}: touched the cells of the emitter"

/-- Deploys a contract on both sides, which must agree.  The deployer pays
the ether sent. -/
def deploy (net : Net) (contract : Contract) (deployer address : Address)
    (args : Values contract.ctorParams) (value : U256 := 0) (tx : Transaction := {})
    (share : Bool := true) : Except String Net := do
  let compiled ← Compile.compile contract share
  let data := wordBytes (Values.encode contract.ctorParams args)
  let dest := net.world.account address
  if dest.nonce ≠ 0 ∨ dest.code.size ≠ 0 then throw "deployment: the address is occupied"
  let some funded := net.world.transfer deployer address value
    | throw "deployment: the deployer holds less than it sends"
  let message : Message :=
    { self := address, code := compiled.creation ++ data, caller := deployer, origin := deployer,
      value, tx }
  let machine := execute fuel net.chain.toBlock message (funded.newborn address)
  match machine.outcome, net.chain.deploy contract address deployer args value tx with
  | .returned code, .ok chain =>
    if code != compiled.runtime ++ wordBytes (chain.accounts address).immutables then
      throw "wrong deployed image"
    let world := machine.world.installCode address code
    let program ← Program.ofContract contract share
    let net := { net with
      chain, world := settled world, addresses := address :: net.addresses
      programs := program address :: net.programs }
    let net ← net.track chain world
    net.agree "deployment"
    return net
  | .reverted data, .error failure =>
    if data != failure.data then
      throw s!"deployment: reverted {Hex.encode data}, expected {Hex.encode failure.data}"
    throw s!"deployment reverted on both sides with {Hex.encode data}"
  | .returned _, .error failure =>
    throw s!"deployment: the code deployed, expected a revert with {Hex.encode failure.data}"
  | .reverted data, .ok _ => throw s!"deployment: reverted {Hex.encode data}, expected success"
  | .failed reason, _ => throw s!"deployment: the machine failed: {reason}"

/-- Sends a transaction on both sides, which must agree; the net after it
and how it ended. A sender that holds less than it sends fails on both.
Supply a meter to check gas-sensitive child calls. A root that runs out
of gas returns a diagnostic because there is no source result to compare. -/
def transact (net : Net) (sender target : Address) (request : Request) (value : U256 := 0)
    (tx : Transaction := {}) (meter : Option Meter := none) : Except String (Net × Ended) := do
  let (shown, data) :=
    match request with
    | .method sig args =>
      let data := calldata sig.name sig.params args
      (s!"{sig.name} {Hex.encode data}", data)
    | .ether => (s!"of {value.toNat} wei", ByteArray.empty)
    | .raw bytes => (Hex.encode ⟨bytes.toArray⟩, ⟨bytes.toArray⟩)
  let some funded := net.world.transfer sender target value
    | match net.chain.transact sender target request value tx with
      | .error failure =>
        if failure.data.size != 0 then
          throw s!"call {shown}: the sender holds too little, expected {Hex.encode failure.data}"
        return (net, .reverted .empty)
      | .ok _ => throw s!"call {shown}: the sender holds too little, expected success"
  let message : Message :=
    { self := target, code := net.world.executable target, caller := sender,
      origin := sender, value, data, tx }
  let (machine, schedule, replay) ← match meter with
    | none => pure (execute fuel net.chain.toBlock message funded, Schedule.plain, none)
    | some limit => do
      let (result, schedule, replay) ← limit.execute net.chain.toBlock net.world funded message
      pure (result, schedule, some replay)
  let model := net.chain.transact sender target request value tx schedule
  let net ← match machine.outcome, model with
    | .returned _, .ok (_, chain) => net.track chain machine.world
    | _, _ => pure net
  match net.programs.find? (·.address == target), net.chain.funded sender target value with
  | some p, .ok state =>
    net.agreeIr s!"call {shown}" target (net.intermediate p sender data value state funded tx replay) model
      machine.world
  | _, _ => pure ()
  match machine.outcome, model with
  | .returned out, .ok (expected, chain) =>
    if out != wordBytes expected then
      throw s!"call {shown}: returned {Hex.encode out}, expected {Hex.encode (wordBytes expected)}"
    let net := { net with chain, world := settled machine.world }
    net.agree s!"call {shown}"
    return (net, .returned out)
  | .reverted out, .error failure =>
    if out != failure.data then
      throw s!"call {shown}: reverted {Hex.encode out}, expected {Hex.encode failure.data}"
    return (net, .reverted out)
  | .returned out, .error failure =>
    throw s!"call {shown}: returned {Hex.encode out}, expected a revert with {Hex.encode failure.data}"
  | .reverted out, .ok (expected, _) =>
    throw s!"call {shown}: reverted {Hex.encode out}, expected {Hex.encode (wordBytes expected)}"
  | .failed reason, _ => throw s!"call {shown}: the machine failed: {reason}"

/-- A transaction that calls through a signature, with the words of the
arguments. -/
def send (net : Net) (sender target : Address) (sig : Sig) (args : List U256)
    (value : U256 := 0) (tx : Transaction := {}) (meter : Option Meter := none) :
    Except String (Net × Ended) :=
  net.transact sender target (.method sig args) value tx meter

/-- A transaction with typed arguments. -/
def call (net : Net) (sender target : Address) (sig : Sig) (args : Values sig.params)
    (value : U256 := 0) (tx : Transaction := {}) (meter : Option Meter := none) :
    Except String (Net × Ended) :=
  net.send sender target sig (Values.encode sig.params args) value tx meter

/-- A transaction that sends ether alone. -/
def pay (net : Net) (sender target : Address) (value : U256)
    (tx : Transaction := {}) (meter : Option Meter := none) : Except String (Net × Ended) :=
  net.transact sender target .ether value tx meter

end Net

end Omegyu.Check
