import Omegyu.Compile.Contract
import Omegyu.Ir.Law.Avoids
import Omegyu.Ir.Law.Pass
import Omegyu.Compile.Law.Lower.StorageImage
import Omegyu.Lang.Related
import Omegyu.Logic.Wire

/-!
# What lowering keeps

The statements of the correctness of lowering, for the whole language.
`RuntimeSound C` says that the runtime code of a contract does with the
bytes of a call what `Contract.call` says the contract does, from a machine
that represents the source state (`World`); `RuntimeAvoids C` that it then
leaves the emitter's cells alone, which `Emit.Sound` asks; `CreationSound`
and `CreationAvoids` say the same of the creation code and
`Contract.deploy`.  `runtime_lowered` and `creation_lowered` pass them
through the optimiser to what `Compile.lowered` returns, for every
contract.

In `World`, the machine holds the physical image of each stored value
at the slots tracked by `used`. The relation also covers the balance,
creator nonce, other accounts, logs and canonical storage (`Canonical`). A load trusts
the words it reads. Calls made (`State.calls`) are absent from the machine.
Deployment establishes `Canonical` and every compiled store keeps it;
foreign code must preserve the relation when it returns successfully.

What a value is in code (`Leaves`): the words of its leaves; a byte string
or an array the address of memory, between `lo` and the heap, below
`2 ^ 64`, where its length or count is, then its bytes or the leaves of its
values.

The hash is assumed to separate (`Hash.Separates`) only on the inputs the
run hashes: those on the way to the places it reads and writes
(`Contract.Covered`), never on all inputs, which no function to 256 bits
does.

An explicit panic, including 0x41, is a source failure and must match
exactly. A compiler capacity failure carries the request evaluated by
this run. `Final` requires independent arithmetic evidence that this
request exceeded the relevant bound. Emission erases the diagnostic
to the standard panic payload only after optimization has preserved it.
-/

namespace Omegyu.Compile

/-- The answer to an external interaction after payment. -/
abbrev Caller := Ir.CallSpec → Address → U256 → ByteArray → Ir.Machine → Ir.Answer

namespace Sim

/-- The facts of a call, the same in the source's context and the
intermediate code's. -/
structure Facts (ctx : Context) (c : Ir.Context) : Prop where
  address : c.address = ctx.self
  caller : c.caller = ctx.caller
  origin : c.origin = ctx.origin
  callvalue : c.callvalue = ctx.callvalue
  sameBlock : c.block = ctx.toBlock
  sameTx : c.tx = ctx.tx

/-- A region of the contract's storage on the machine. -/
def region (m : Ir.Machine) : Region → U256 → U256
  | .persistent => m.storage
  | .transient => m.transient

/-- The first `n` words kept at a place. -/
def stored (st : State) (r : Region) (name : String) (path : List Step) (n : Nat) :
    List U256 :=
  (List.range n).map fun i => st.region r ⟨name, path, i⟩

/-- Each live buffer fits the representation established by a store.
Static source words are canonical, including the inactive parts of sums. -/
def Canonical (l : Layout) (st : State) : Prop :=
  ∀ p ∈ l.placed, ∀ path τ, p.decl.shape.Direct path τ →
    τ.StorageFits (st.read p.decl.region p.decl.name path τ) ∧
    (τ.dynamic = false → τ.valid (stored st p.decl.region p.decl.name path τ.size) = true)

/-- All hashes on the way to one physical word of a value. -/
def Tracked (used : Slot.Footprint) (p : Placed) (path : List Step) (t : Slot.Trace) :
    Prop :=
  let full := Slot.extend (p.trace path 0) t
  Slot.Used keccakWords (used p.decl.region) (BitVec.ofNat 256 p.base) full.1.reverse full.2

/-- Each tracked physical word at a source place holds the corresponding
word of the value's storage image. -/
def Kept (l : Layout) (used : Slot.Footprint) (st : State) (m : Ir.Machine) : Prop :=
  ∀ p ∈ l.placed, ∀ path τ, p.decl.shape.Direct path τ → ∀ t w,
    τ.image (st.read p.decl.region p.decl.name path τ) t w → Tracked used p path t →
    region m p.decl.region (Slot.of keccakWords p.base (Slot.extend (p.trace path 0) t)) = w

/-- How the source describes other accounts. The relation may constrain
their code and storage. It must account for ether and survive a credit,
including creation of an empty account by a zero payment. -/
structure Models (owner : Address) where
  rel : (Address → Account) → Evm.World → Prop
  balance : ∀ o w, rel o w → ∀ a, a ≠ owner → (o a).balance = (w.account a).balance
  credit : ∀ o w a amount, a ≠ owner → rel o w →
    rel (fun b => if b = a then { o b with balance := (o b).balance + amount } else o b)
      (w.credit a amount)

/-- A source state on the machine. -/
structure World (l : Layout) (used : Slot.Footprint) {owner : Address}
    (R : Models owner) (st : State) (m : Ir.Machine) : Prop where
  kept : Kept l used st m
  canonical : Canonical l st
  balance : m.balance = st.balance
  others : R.rel st.others m.world
  logs : m.logs = st.logs.map fun e => ⟨e.topics, e.data⟩
  nonce : (m.world.account owner).nonce = st.nonce

/-- `n` words of memory from a byte address. -/
def wordsAt (M : Ir.Memory) (p n : Nat) : List U256 :=
  (List.range n).map fun i => M.loadWord (p + 32 * i)

/-- A byte string in memory at `p`: its length, then its bytes and zeros up
to a whole word, from `lo` up to the heap, which is below `2 ^ 64`. -/
def Text (M : Ir.Memory) (lo heap p : Nat) (v : List UInt8) : Prop :=
  lo ≤ p ∧ p + 32 + 32 * ((v.length + 31) / 32) ≤ heap ∧ heap < 2 ^ 64 ∧
    M.loadWord p = BitVec.ofNat 256 v.length ∧
      wordsAt M (p + 32) ((v.length + 31) / 32) = Bytes.pack v

mutual
/-- The words of the leaves of a value (`leaves`), in memory `M` whose
values lie from `lo` up to the heap: a static leaf its words; a byte string
its address (`Text`); an array its address, where its exact count is, then the
leaves of its values, `a.size` words each. A sum has a single-word
tag and the leaves of every alternative, including the inactive ones. -/
def Leaves (M : Ir.Memory) (lo heap : Nat) : (τ : Ty) → τ.denote → List U256 → Prop
  | .tuple τs _, vs, ws => LeavesAll M lo heap τs vs ws
  | .vector a n _, vs, ws => ws.length = n * a.size ∧
    ∀ i (lt : i < vs.1.length), Leaves M lo heap a vs.1[i] ((ws.drop (i * a.size)).take a.size)
  | .bytes, v, ws | .string, v, ws => ∃ p : U256, ws = [p] ∧ Text M lo heap p.toNat v
  | .array a, vs, ws => ∃ p : U256, ws = [p] ∧ lo ≤ p.toNat ∧
    p.toNat + 32 + 32 * a.size * vs.length ≤ heap ∧ heap < 2 ^ 64 ∧
    (M.loadWord p.toNat).toNat = vs.length ∧
    ∀ i (lt : i < vs.length),
      Leaves M lo heap a vs[i] (wordsAt M (p.toNat + 32 + 32 * a.size * i) a.size)
  | .sum τs _ _, v, ws =>
    (ws.head? = some (BitVec.ofNat 256 (Choice.index τs v)) ∧ τs.length < 2 ^ 256) ∧
    LeavesAll M lo heap τs (Choice.spread τs v) ws.tail
  | τ, v, ws => ws = τ.encode v
/-- `Leaves` of the members of a tuple, one after the other. -/
def LeavesAll (M : Ir.Memory) (lo heap : Nat) : (τs : List Ty) → Values τs → List U256 → Prop
  | [], _, ws => ws = []
  | τ :: τs, (x, xs), ws =>
    Leaves M lo heap τ x (ws.take τ.size) ∧ LeavesAll M lo heap τs xs (ws.drop τ.size)
end

/-- Expressions that compute the leaves of a value. -/
def Rep (c : Ir.Context) (ρ : Ir.Vars) (m : Ir.Machine) (lo : Nat) (τ : Ty) (v : τ.denote)
    (ws : List Ir.Expr) : Prop :=
  Leaves m.memory lo m.heap τ v (ws.map (·.eval c ρ))

/-- Each source variable's words compute its value. -/
def Env (c : Ir.Context) (Γ : Pairs Ty.denote Words) (ρ : Ir.Vars) (m : Ir.Machine) (lo : Nat) :
    Prop :=
  ∀ p ∈ Γ, Rep c ρ m lo p.1 p.2.1 p.2.2

/-- A compiler limit with a request that actually exceeds its bound.
No revert byte string satisfies this predicate. -/
def _root_.Omegyu.Ir.Outcome.Exhausted : Ir.Outcome → Prop
  | .limited d => d.Exceeds
  | _ => False

/-- What a continuation must accept on the failure path of a capacity
check. A caller must prove the bound was crossed before using it. -/
def AllowsLimit (post : Ir.Outcome → Prop) : Prop :=
  ∀ d : Ir.Demand, d.Exceeds → post (.limited d)

/-- How a piece of code ends against how its source does, memory aside: as
`ok` says when the source goes on, with the failure's data when it fails. -/
def Ends {β : Type} (ok : Ir.Outcome → β → State → Prop) :
    Ir.Outcome → Except Failure (β × State) → Prop
  | o, .ok (v, st) => ok o v st
  | .reverted data, .error f => data = f.data
  | _, .error _ => False

/-- Lowering matches the source or proves a specific capacity failure. -/
def Final {β : Type} (ok : Ir.Outcome → β → State → Prop) (o : Ir.Outcome)
    (r : Except Failure (β × State)) : Prop :=
  o.Exhausted ∨ Ends ok o r

/-- A call exceeds a capacity, or ends with the bytes the source returns
and a machine that represents its state, or reverts with the data of its
failure. -/
def Agrees (W : State → Ir.Machine → Prop) :
    Ir.Outcome → Except Failure (ByteArray × State) → Prop :=
  Final fun o out st => match o with
    | .returned data m => data = out ∧ W st m
    | _ => False

/-- A constructor returns the executable prefix followed by all its
result words. The plain deployment instruction copies the prefix alone. -/
def Installed (runtime : ByteArray) (W : State → Ir.Machine → Prop) :
    Ir.Outcome → Unit → State → Prop
  | .deployed m, _, st => st.immutables = [] ∧ W st m
  | .returned data m, _, st => data = runtime ++ wordBytes st.immutables ∧ W st m
  | _, _, _ => False

/-- The executable prefix lies immediately before the constructor arguments. -/
def InitCode (c : Ir.Context) (runtime : ByteArray) : Prop :=
  c.calldata = .empty ∧ ∃ ctor args : ByteArray,
    c.code = ctor ++ runtime ++ args ∧ c.codeEnd = ctor.size + runtime.size

/-- A deployment exceeds a capacity, returns the installed image, or
reverts with the source failure. -/
def Deploys (runtime : ByteArray) (W : State → Ir.Machine → Prop)
    (o : Ir.Outcome) (r : Except Failure State) : Prop :=
  Final (Installed runtime W) o (r.map fun st => ((), st))

/-- Only hashes for the live words of this particular value are needed. -/
def Places (l : Layout) (used : Slot.Footprint) (r : Region) (name : String)
    (path : List Step) (τ : Ty) (x : τ.denote) : Prop :=
  ∀ p ∈ l.placed, p.decl.region = r → p.decl.name = name → ∀ t w,
    τ.image x t w → Tracked used p path t

/-- A property of each turn of a loop that the turns before it reach. -/
def turnsHold {σ : Type} (each : Nat → σ → State → Prop)
    (step : Nat → σ × State → Except Failure (σ × State)) : (n i : Nat) → σ × State → Prop
  | 0, _, _ => True
  | n + 1, i, (acc, s) =>
    each i acc s ∧ ∀ r, step i (acc, s) = .ok r → turnsHold each step n (i + 1) r

/-- The implementation at this particular target respects the caller's
layout. Only the success flag and the caller's state are observed. -/
def Delegates (W : State → Ir.Machine → Prop) (ctx : Context) (call : Caller)
    (target : Address) (data : List UInt8) (st : State) (gas : CallGas) : Prop :=
  ∀ m, W st m →
    match call ⟨.delegate, gas⟩ target 0 ⟨data.toArray⟩ m,
        ctx.oracle.delegate ⟨ctx.toEnv, gas⟩ target data (st.record (.delegate target data gas)) with
    | .returned _ after, .ok next => W next after
    | .reverted _, .error _ => True
    | _, _ => False

/-- A method needs code. A call expecting no words observes absence
through EXTCODESIZE. Other calls detect absence through a short reply unless a native function answers. -/
def MissingCode (tx : Evm.Transaction) (i : Interaction) (m : Ir.Machine) : Prop :=
  match i.request with
  | .ether | .raw _ => False
  | .method sig _ => if sig.result.size = 0 then BitVec.ofNat 256 (m.codeSize i.target) = 0
      else m.codeSize i.target = 0 ∧ tx.precompiles i.target = none

/-- The signature sets the mode. Raw calls and ether alone use CALL. -/
def mode : Request → Ir.CallKind
  | .ether | .raw _ => .ordinary
  | .method sig _ => .ofView sig.view

/-- Only a typed method reads successful reply data. -/
def Returns : Request → ByteArray → List U256 → Prop
  | .method .., actual, ws => actual = wordBytes ws ∧ 32 * ws.length < 2 ^ 64
  | _, _, _ => True

/-- Raw calls discard failure data. Other calls bubble it up. -/
def Reverts : Request → ByteArray → ByteArray → Prop
  | .raw _, _, _ => True
  | _, actual, expected => actual = expected

/-- The oracle describes this request in the state at callee entry.
A view discards the oracle's resulting state. Other calls include all
effects of the callee, including callbacks. A typed call without code
must fail in the source even if the EVM accepts it with empty data. -/
structure Answers (W : State → Ir.Machine → Prop) (ctx : Context) (call : Caller)
    (i : Interaction) (made : State) (gas : CallGas) : Prop where
  respond : ∀ (kind : Ir.CallKind) (m : Ir.Machine), W made m →
    mode i.request = kind → ¬MissingCode ctx.tx i m →
    match call ⟨kind, gas⟩ i.target i.value i.request.data m, ctx.oracle.respond ⟨ctx.toEnv, gas⟩ i made with
    | .returned out after, .ok (ws, st') =>
      Returns i.request out ws ∧ W (if kind.noTransfer then made else st') after
    | .reverted data, .error f => Reverts i.request data f.data
    | _, _ => False
  noCode : ∀ m, W made m → MissingCode ctx.tx i m →
    ∃ f, ctx.oracle.respond ⟨ctx.toEnv, gas⟩ i made = .error f ∧ f.data = .empty

/-- A reached constructor agrees on the returned address and the
resumed state, including a consumed nonce even if the address is zero.
The DSL never observes the constructor's return buffer. -/
def Creates (W : State → Ir.Machine → Prop) (ctx : Context) (children : Ir.Children)
    (req : CreationRequest) (st : State) : Prop :=
  ∀ m, W st m →
    let actual := children.create req.value ⟨req.init.toArray⟩ req.salt m
    let source := ctx.oracle.create ctx.toEnv req (st.record (.create req))
    actual.1 = source.1.toWord ∧ W source.2 actual.2.2

/-- A selector-free read agrees on both the flag and the exact bytes.
The reply must fit the heap model. Both branches preserve source state. -/
def Inspects (W : State → Ir.Machine → Prop) (ctx : Context) (call : Caller)
    (target : Address) (data : List UInt8) (st : State) (gas : CallGas) : Prop :=
  let result := ctx.oracle.staticCall ⟨ctx.toEnv, gas⟩ target data st
  result.2.length < 2 ^ 64 ∧ ∀ m, W st m →
    match call ⟨.static, gas⟩ target 0 ⟨data.toArray⟩ m with
    | .returned out after => result.1 = true ∧ out = ⟨result.2.toArray⟩ ∧ W st after
    | .reverted out => result.1 = false ∧ out = ⟨result.2.toArray⟩

/-- What foreign code must do at a reached call. A failed payment
never enters the callee. Delegation runs in the host's account. -/
def Interacts (W : State → Ir.Machine → Prop) (ctx : Context) (children : Ir.Children) :
    CallRecord → State → Prop
  | .call i gas, st => ∀ made, st.calling (mode i.request).noTransfer ctx.self i gas = .ok made →
      Answers W ctx children.call i made gas
  | .hasCode target, st => ∀ m, W st m →
      m.codeSize target < 2 ^ 256 ∧
        ctx.oracle.hasCode target (st.account ctx.self target) = decide (m.codeSize target ≠ 0)
  | .staticCall target data gas, st => Inspects W ctx children.call target data st gas
  | .delegate target data gas, st => Delegates W ctx children.call target data st gas
  | .create req, st => Creates W ctx children req st

/-- Coverage follows successful evaluations to the exact storage
locations and requests they reach, including the state at each call. -/
def _root_.Omegyu.Stmt.Covered {ι : Operand}
    (H : Region → String → List Step → (τ : Ty) → τ.denote → Prop)
    (A : CallRecord → State → Prop) :
    {τ : Ty} → Stmt Ty.denote ι τ → Context → State → Prop
  | _, .ret _, _, _ => True
  | _, .bind x k, c, s =>
    x.Covered H A c s ∧ ∀ v s', x.run c s = .ok (v, s') → (k v).Covered H A c s'
  | _, .ite b t e, c, s => ∀ chosen, b.eval c = .ok chosen →
    if chosen then t.Covered H A c s else e.Covered H A c s
  | τ, .load r, c, st => ∀ path, r.path.eval c = .ok path →
    H r.region r.name path τ (st.read r.region r.name path τ)
  | _, .store (τ := τ) r e, c, _ => ∀ path, r.path.eval c = .ok path →
    ∀ x, e.eval c = .ok x → H r.region r.name path τ x
  | _, .loop n init body, c, s => ∀ count start, n.eval c = .ok count → init.eval c = .ok start →
    turnsHold (fun i acc s => (body (BitVec.ofNat 256 i) acc).Covered H A c s)
      (fun i (acc, s) => (body (BitVec.ofNat 256 i) acc).run c s) count.toNat 0 (start, s)
  | _, .call t sig e xs gas, c, s =>
    ∀ to, t.eval c = .ok to → ∀ sent, e.eval c = .ok sent → ∀ vs, xs.values c = .ok vs →
      A (.call ⟨to, sent, .method sig (Values.encode sig.params vs)⟩ gas) s
  | _, .transfer t e gas _, c, s =>
    ∀ to, t.eval c = .ok to → ∀ sent, e.eval c = .ok sent → A (.call ⟨to, sent, .ether⟩ gas) s
  | _, .hasCode e, c, s => ∀ a, e.eval c = .ok a → A (.hasCode a) s
  | _, .staticCall xs gas, c, s =>
    ∀ to data, xs.values c = .ok (to, data, ()) → A (.staticCall to data gas) s
  | _, .rawCall xs gas, c, s =>
    ∀ to sent data, xs.values c = .ok (to, sent, data, ()) → A (.call ⟨to, sent, .raw data⟩ gas) s
  | _, .create xs, c, s =>
    ∀ init value, xs.values c = .ok (init, value, ()) → init.length ≤ 49152 →
      A (.create ⟨value, init, none⟩) s
  | _, .create2 xs, c, s =>
    ∀ init salt value, xs.values c = .ok (init, salt, value, ()) → init.length ≤ 49152 →
      A (.create ⟨value, init, some salt⟩) s
  | _, .delegateCall xs gas, c, s =>
    ∀ to data, xs.values c = .ok (to, data, ()) → A (.delegate to data gas) s
  | _, _, _, _ => True

/-- Assumptions on locations and foreign implementations reached during
the dispatched call. Unused routes impose no interaction obligations. -/
def _root_.Omegyu.Contract.Covered (C : Contract) (used : Slot.Footprint) (ctx : Context)
    (R : Models ctx.self) (children : Ir.Children) (data : ByteArray) (st : State) : Prop :=
  let ctx := { ctx with input := data }
  (data.size = 0 → ∀ r ∈ C.receive,
    (r.body (V := Ty.denote)).indexed.Covered (Places C.layout used)
      (Interacts (World C.layout used R) ctx children) ctx st) ∧
  (4 ≤ data.size → ∀ m ∈ C.route (U256.ofBytes (data.extract 0 4)),
    m.payable = true ∨ ctx.callvalue = 0 → ∀ args, Values.read m.params data 4 = some args →
    (Fn.apply m.body args).indexed.Covered (Places C.layout used)
      (Interacts (World C.layout used R) ctx children) ctx st)

/-- The same coverage condition for a constructor with decoded arguments. -/
def _root_.Omegyu.Contract.CtorCovered (C : Contract) (used : Slot.Footprint)
    (ctx : Context) (R : Models ctx.self) (children : Ir.Children) (args : ByteArray) (st : State) : Prop :=
  let ctx := { ctx with input := .empty }
  C.ctorPayable = true ∨ ctx.callvalue = 0 → ∀ values, Values.read C.ctorParams args 0 = some values →
    (Fn.apply C.ctor values).indexed.Covered (Places C.layout used)
      (Interacts (World C.layout used R) ctx children) ctx st

/-- A call without bytecode or a native function can return empty data or fail with empty data. -/
def EmptyReply (tx : Evm.Transaction) (call : Caller) : Prop :=
  ∀ kind a v input (m : Ir.Machine), m.codeSize a = 0 → tx.precompiles a = none →
    call kind a v input m = .returned .empty m ∨ call kind a v input m = .reverted .empty

/-- What a run from a machine assumes of the hash, the other accounts and
the memory: the premises of the theorems below. -/
structure Assumes (C : Contract) (used : Slot.Footprint) (scratch : Nat)
    (ctx : Context) (R : Models ctx.self) (c : Ir.Context) (st : State) (m : Ir.Machine) :
    Prop where
  separates : Hash.Separates keccakWords used C.layout
  facts : Facts ctx c
  unguarded : c.cells = none
  empty : EmptyReply ctx.tx c.call
  world : World C.layout used R st m
  heap : scratch ≤ m.heap
  bounded : m.heap < 2 ^ 64

/-- The executing frame has the typed constructor value installed at
the end of its executable instructions. The code can belong to another
account during delegation. -/
def Constants (ctx : Context) (c : Ir.Context) (result : Ty) : Prop :=
  result.dynamic = false ∧ c.codeEnd < 2 ^ 256 ∧
    ∃ (v : result.denote) (pre : ByteArray), ctx.immutables = result.encode v ∧
      c.code = pre ++ wordBytes ctx.immutables ∧ c.codeEnd = pre.size

/-- The code holds the words of the value this frame reads as installed,
at the end of its executable instructions. -/
def ReadsInstalled (ctx : Context) (c : Ir.Context) (ι : Operand) : Prop :=
  ι.ty.dynamic = false ∧ c.codeEnd < 2 ^ 256 ∧
    ∃ (v : ι.ty.denote) (pre post : ByteArray), ι.ty.decode ctx.immutables = v ∧
      c.code = pre ++ wordBytes (ι.ty.encode v) ++ post ∧ c.codeEnd = pre.size

/-- The runtime code of a contract does with the bytes of a call what the
contract does. -/
def RuntimeSound (C : Contract) : Prop :=
  ∀ (code : Ir.Code) (g : Lowering), (runtime C).run { slots := slots C } = .ok (code, g) →
    ∀ used ctx R c st m, Assumes C used g.scratch ctx R c st m →
      Constants ctx c C.ctorResult → c.calldata.size < 2 ^ 64 →
      C.Covered used ctx R c.toChildren c.calldata st →
      Agrees (World C.layout used R) (code.run c {} m) (C.call ctx c.calldata st)

/-- The runtime code of a contract leaves alone the cells above its scratch
memory and below the heap. -/
def RuntimeAvoids (C : Contract) : Prop :=
  ∀ (code : Ir.Code) (g : Lowering), (runtime C).run { slots := slots C } = .ok (code, g) →
    ∀ used ctx R c st m, Assumes C used g.scratch ctx R c st m →
      Constants ctx c C.ctorResult → c.calldata.size < 2 ^ 64 →
      C.Covered used ctx R c.toChildren c.calldata st →
      ∀ cells : Ir.Cells, g.scratch ≤ cells.lo → cells.hi ≤ m.heap → Ir.Avoids cells c code m

/-- The constructor's arguments: what follows the creation code. -/
def ctorArgs (c : Ir.Context) : ByteArray := c.code.extract c.codeEnd c.code.size

/-- The creation code of a contract deploys it as `Contract.deploy` does. -/
def CreationSound (C : Contract) : Prop :=
  ∀ (image : ByteArray) (code : Ir.Code) (g : Lowering),
    (creation C image.size).run { slots := slots C } = .ok (code, g) →
    ∀ used ctx R c st m, Assumes C used g.scratch ctx R c st m →
      InitCode c image → c.code.size < 2 ^ 64 →
      C.CtorCovered used ctx R c.toChildren (ctorArgs c) st →
      Deploys image (World C.layout used R) (code.run c {} m) (C.deploy ctx (ctorArgs c) st)

/-- The creation code of a contract leaves the cells alone. -/
def CreationAvoids (C : Contract) : Prop :=
  ∀ (image : ByteArray) (code : Ir.Code) (g : Lowering),
    (creation C image.size).run { slots := slots C } = .ok (code, g) →
    ∀ used ctx R c st m, Assumes C used g.scratch ctx R c st m →
      InitCode c image → c.code.size < 2 ^ 64 →
      C.CtorCovered used ctx R c.toChildren (ctorArgs c) st →
      ∀ cells : Ir.Cells, g.scratch ≤ cells.lo → cells.hi ≤ m.heap → Ir.Avoids cells c code m

/-- What `Compile.lowered` returns for the runtime code, optimised, does
what the contract does and leaves the cells alone. -/
def LoweredSound (C : Contract) : Prop :=
  ∀ {backend : Target} {share : Bool} {program : Ir.Code} {scratch : Nat},
    lowered (slots C) (runtime C) share backend = .ok (program, scratch) →
    ∀ {used : Slot.Footprint} {ctx : Context} {c : Ir.Context}
    {R : Models ctx.self} {st : State} {m : Ir.Machine}, Assumes C used scratch ctx R c st m →
    Constants ctx c C.ctorResult → c.calldata.size < 2 ^ 64 →
    C.Covered used ctx R c.toChildren c.calldata st →
    Agrees (World C.layout used R) (program.run c {} m) (C.call ctx c.calldata st) ∧
      ∀ cells : Ir.Cells, scratch ≤ cells.lo → cells.hi ≤ m.heap → Ir.Avoids cells c program m

/-- What `Compile.lowered` returns for the creation code, optimised, does
what the contract's deployment does and leaves the cells alone. -/
def LoweredCreationSound (C : Contract) : Prop :=
  ∀ {image : ByteArray} {backend : Target} {share : Bool} {program : Ir.Code} {scratch : Nat},
    lowered (slots C) (creation C image.size) share backend = .ok (program, scratch) →
    ∀ {used : Slot.Footprint} {ctx : Context} {c : Ir.Context}
    {R : Models ctx.self} {st : State} {m : Ir.Machine}, Assumes C used scratch ctx R c st m →
    InitCode c image → c.code.size < 2 ^ 64 →
    C.CtorCovered used ctx R c.toChildren (ctorArgs c) st →
    Deploys image (World C.layout used R) (program.run c {} m) (C.deploy ctx (ctorArgs c) st) ∧
      ∀ cells : Ir.Cells, scratch ≤ cells.lo → cells.hi ≤ m.heap → Ir.Avoids cells c program m

end Sim
end Omegyu.Compile
