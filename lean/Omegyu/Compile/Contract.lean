import Omegyu.Compile.Assembly
import Omegyu.Compile.Assembly.Check
import Omegyu.Compile.Emit
import Omegyu.Compile.Emit.Check
import Omegyu.Compile.Lower
import Omegyu.Compile.Lower.Immutable
import Omegyu.Compile.Order
import Omegyu.Compile.Target
import Omegyu.Evm.Asm.Decode
import Omegyu.Ir.Pass
import Omegyu.Logic.StorageWindow

/-!
# From contracts to code

The code of a contract: a dispatcher that selects a method by the first four
bytes of the call data, each method reading its arguments from the call data
as the ABI lays out static values, and the creation code that runs the
constructor and returns the runtime code.

Arguments are validated as Solidity validates them: a word that is not the
encoding of a value of its type reverts without data, as does a call that is
too short, names no method or sends ether to a method that is not payable.

A contract is lowered to intermediate code (`Lower`), optimised by passes
proved to keep what code does (`Omegyu/Ir/Law`), and emitted as assembly
(`Emit`).
-/

namespace Omegyu.Compile

open Omegyu.Evm
open Emit (emitted emittedChecked)

/-- A function's statement at the leaves of its arguments. -/
def applied {ι : Operand} : {params : List Ty} → Fn Words ι params result →
    List (List Ir.Expr) → LowerM (Stmt Words ι result)
  | [], f, _ => pure f
  | _ :: _, f, ws :: rest => applied (f ws) rest
  | _ :: _, _, [] => throw "a function was given fewer arguments than it has parameters"

/-- Reverts when ether was sent. -/
def rejectValue (rest : Ir.Code) : Ir.Code := .branch (.env .callvalue) revertEmpty rest

/-- Returns a method's result, encoded. -/
def returned (τ : Ty) (ws : List Ir.Expr) : LowerM Ir.Code := do
  if ws.isEmpty then return .stop
  encoded none [τ] ws fun offset size => pure (.ret offset size)

/-- A method's code: its arguments read from the call data after the
selector, then its body. -/
def method {ι : Operand} (m : Method ι) : LowerM Ir.Code := do
  let body ← Codec.decode Codec.calldata m.params (lit 4) fun each => do
    stmt (← applied m.body each).indexed (returned m.result) true
  return if m.payable then body else rejectValue body

/-- The code that runs the method a selector names, or reverts.  Up to four
methods are compared in turn, as declared; more are first split in two
around a selector, so a call makes a number of comparisons that grows with
the logarithm of the number of methods.  `depth` bounds the splits. -/
def dispatched (selected : Ir.Expr) : (depth : Nat) → List (U256 × Ir.Code) → Ir.Code
  | depth + 1, methods =>
    if methods.length ≤ 4 then compared methods
    else
      let sorted := sortForDispatch methods fun a b => a.1.toNat ≤ b.1.toNat
      let (low, high) := sorted.splitAt (sorted.length / 2)
      match high with
      | [] => compared methods
      | (pivot, _) :: _ =>
        .branch (.bin .lt selected (.lit pivot)) (dispatched selected depth low)
          (dispatched selected depth high)
  | 0, methods => compared methods
where
  compared (methods : List (U256 × Ir.Code)) : Ir.Code :=
    methods.foldr
      (fun (selector, code) rest => .branch (.bin .eq (.lit selector) selected) code rest)
      revertEmpty

/-- The ordered selector and code pairs passed to the dispatcher. -/
def dispatchTable {ι : Operand} (methods : List (Method ι)) :
    LowerM (List (U256 × Ir.Code)) :=
  methods.mapM fun m => do return (m.selector, ← method m)

/-- The runtime code of a contract. -/
def runtime (c : Contract) : LowerM Ir.Code := do
  let selectors := c.methods.map (·.selector)
  if selectors.eraseDups.length ≠ selectors.length then
    throw s!"two methods of {c.name} have the same selector"
  let selected ← freshVar
  let methods ← dispatchTable c.methods
  let dispatch := dispatched (.var selected) methods.length methods
  -- Data too short to name a method: with a receiver, no data at all is
  -- ether sent alone.
  let short ← match c.receive with
    | none => pure revertEmpty
    | some receiver => do
      let body ← stmt (receiver.body (V := Words)).indexed (fun _ => pure .stop) true
      pure (.branch (.env .calldatasize) revertEmpty body)
  return .branch (.bin .lt (.env .calldatasize) (lit 4)) short
    (.let_ selected (.bin .shr (lit 0xe0) (.input .calldata (lit 0))) dispatch)

/-- A constructor with no result uses the emitter's plain code copy.
Otherwise the scratch space must hold the complete deployed image. -/
def install (size : Nat) (values : List Ir.Expr) : LowerM Ir.Code := do
  if values.isEmpty then return .deploy
  reserve (size + 32 * values.length)
  return Immutable.install size values

/-- The constructor at the words of its arguments, followed by installation. -/
def construct {params : List Ty} {result : Ty} (size : Nat)
    (ctor : Fn Words .unit params result)
    (each : List (List Ir.Expr)) : LowerM Ir.Code := do
  stmt (← applied ctor each).indexed (install size) true

/-- Reads the constructor's arguments, which follow the creation code, and
goes on with the leaves of each. -/
def ctorArguments (τs : List Ty) (use : List (List Ir.Expr) → LowerM Ir.Code) :
    LowerM Ir.Code := do
  let words := Values.headSize τs
  if Values.dynamic τs then
    copiedValues .constructorArgs τs use
  else
    let read := Codec.components (Codec.memory (lit 0) (lit (32 * words))) (lit 0) τs 0
      (lit (32 * words)) use
    -- Values of no words are read from no data; others are copied to
    -- scratch memory.
    if words = 0 then read
    else do
      reserve (32 * words)
      let body ← read
      return .branch (.bin .lt (.env .codesize) (.bin .add (.env .codeEnd) (lit (32 * words))))
        revertEmpty (.codecopy (lit 0) (.env .codeEnd) (lit (32 * words)) body)

/-- The creation code before the runtime code: the constructor, run on the
arguments that follow the creation code, then the return of the runtime
code. -/
def creation (c : Contract) (runtimeSize : Nat) : LowerM Ir.Code := do
  let read ← ctorArguments c.ctorParams (construct runtimeSize c.ctor)
  return if c.ctorPayable then read else rejectValue read

/-- The code of a compiled contract. -/
structure Compiled (target : Target := .prague) where
  /-- Executable runtime prefix, before any constructor result. -/
  runtime : ByteArray
  /-- What a deployment sends, before the constructor's arguments. -/
  creation : ByteArray
  /-- Execution starts in the dispatcher, before any immutable data. -/
  nonempty : runtime.size ≠ 0
  /-- The prefix is permitted as deployed code by EIP-3541. -/
  allowed : runtime.data[0]? ≠ some 0xef

/-- Appending any immutable data leaves the dispatcher at byte zero,
so a deployed image can never be a delegation indicator. -/
theorem Compiled.ordinary {target : Target} (p : Compiled target) (data : ByteArray) :
    (p.runtime ++ data).data[0]? ≠ some 0xef := by
  have pos : 0 < p.runtime.data.size := Nat.pos_of_ne_zero p.nonempty
  rw [ByteArray.data_append, Array.getElem?_append_left pos]
  exact p.allowed

/-- The slot of each root, as the contract's layout places it. -/
def slots (c : Contract) : List ((Region × String) × Nat) :=
  c.layout.placed.map fun p => ((p.decl.region, p.decl.name), p.base)

/-- The code of assembly, improved first: the improvement is kept when the
checker relates it to the code, which is what
`Assembly.optimiseChecked_sound` asks.  The bytes are checked to decode
back to the assembly, which is what `Evm.assemble_sound` asks. -/
def assembled (code : Array Instr) (target : Target := .prague) : Except String ByteArray :=
  assembleChecked (Assembly.optimiseChecked code target.fork) target.permits

/-- The outlining heuristic models an internal call with two label
pushes, two jumps, two destinations and one move. The sharing proof
is independent of the accuracy of these estimates. -/
def outlinePrices (fork : Fork) : Ir.Outline.Prices :=
  let gas (o : Op) : Int := fork.isa.base o
  let push := gas (.push 2 0)
  let move := gas (.swap 0)
  { left := Emit.leftover
    deposit := fork.system.depositPerByte
    popGas := gas .pop
    pushGas := push
    moveGas := move
    callGas := 2 * (push + gas .jump + gas .jumpdest) + move
    unfusedGas := push + gas .jumpi - gas .or }

/-- The intermediate code of a piece of a contract, optimised with its
repeated code shared when `share`, and how far it uses memory as scratch. -/
def lowered (slots : List ((Region × String) × Nat)) (code : LowerM Ir.Code)
    (share : Bool := true) (target : Target := .prague) : Except String (Ir.Code × Nat) := do
  let (program, g) ← code.run { slots }
  let prices := outlinePrices target.fork
  return (if share then program.optimiseShared prices else program.optimise, g.scratch)

/-- Compile a DSL constructor for a given runtime prefix. This establishes
deployment semantics only. The prefix needs its own runtime proof. -/
def link (c : Contract) (runtimeCode : ByteArray) (share : Bool := true)
    (target : Target := .prague) : Except String (Compiled target) := do
  let slots := slots c
  if !c.layout.checkedHeaders then
    throw s!"storage overlap in {c.name} at the start of hashed list, array or byte data"
  if bad : runtimeCode.size = 0 ∨ runtimeCode.data[0]? = some 0xef then
    throw s!"the runtime of {c.name} is empty or starts with 0xef"
  else
    let installedSize := runtimeCode.size + 32 * c.ctorResult.size
    if installedSize > 24576 then
      throw s!"the runtime code of {c.name} is {installedSize} bytes, over EIP-170's 24576"
    let (program, scratch) ← lowered slots (creation c runtimeCode.size) share target
    let ctor ← assembled (← emittedChecked program scratch runtimeCode.size).1 target
    return { runtime := runtimeCode, creation := ctor ++ runtimeCode
             nonempty := fun empty => bad (.inl empty), allowed := fun marker => bad (.inr marker) }

/-- Compiles a contract, sharing repeated code when `share`.  The emitted
assembly of both parts is checked against the intermediate code, which is
what `Emit.emittedChecked_sound` asks; code that does not check is a
compile error. -/
def compile (c : Contract) (share : Bool := true) (target : Target := .prague) :
    Except String (Compiled target) := do
  let slots := slots c
  let (program, scratch) ← lowered slots (runtime c) share target
  let runtimeCode ← assembled (← emittedChecked program scratch).1 target
  link c runtimeCode share target

end Omegyu.Compile
