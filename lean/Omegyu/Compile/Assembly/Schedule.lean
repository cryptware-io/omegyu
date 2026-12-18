import Omegyu.Compile.Assembly.Rule
import Omegyu.Compile.Assembly.Stack

/-!
# Schedule operands across an entire basic block

Give each input and result a number. Copies and exchanges only change
which numbers are on the stack. A pure calculation can share a number
with an earlier one. An effect always has its own node, even for two
reads at the same address.

Work backwards from the exit and the effects to find needed operations.
In their original order, take operands directly from the stack on last
use, copying live values and materializing constants on demand. Finish
with the stack requested by the successor. A halt only needs its arguments.

This is a proposal. The final code must pass `Assembly.Check.check`.
-/

namespace Omegyu.Compile.Assembly.Schedule

open Omegyu.Evm (Op)

structure Node where
  op : Op
  args : List Nat
  result : Option Nat
  deriving Inhabited

structure Trace where
  /-- Only literal and code-end pushes can be materialized again. -/
  sources : Array (Option Item)
  nodes : Array Node
  outputs : List Nat
  deriving Inhabited

/-- Record operands before discarding the original stack instructions.
The two orders of a commutative calculation share one key. -/
def trace (body : Array Item) (inputs : Nat) : Option Trace := do
  let mut stack := List.range inputs
  let mut sources := Array.replicate inputs none
  let mut nodes := #[]
  let mut seen : Std.HashMap (Item × List Nat) Nat := {}
  for i in body do
    match i with
    | .op (.dup n) => stack := (← stack[n.val]?) :: stack
    | .op (.swap n) =>
      guard (stack[n.val + 1]?.isSome)
      stack := Shuffle.exchange (n.val + 1) stack
    | .op .pop =>
      guard (!stack.isEmpty)
      stack := stack.drop 1
    | _ =>
      let (takes, leaves) := i.effect
      let (args, rest) := stack.splitAt takes
      guard (args.length == takes && leaves ≤ 1)
      stack := rest
      let key := match args with
        | [a, b] => if b < a && Rule.commutative i.estimate then (i, [b, a]) else (i, args)
        | _ => (i, args)
      if i.effectFree then
        if let some id := seen[key]? then
          stack := id :: rest
          continue
        seen := seen.insert key sources.size
      let result := if leaves == 1 then some sources.size else none
      if let some id := result then
        sources := sources.push (if i.isPush then some i else none)
        stack := id :: rest
      unless i.isPush do
        nodes := nodes.push ⟨← i.op?, args, result⟩
  return ⟨sources, nodes, stack⟩

/-- Count each use of a needed result exactly once, including uses by
the exit. The order in `nodes` is topological. -/
def needed (t : Trace) (outputs : List Nat) : List Node × Array Nat := Id.run do
  let count (uses : Array Nat) (id : Nat) := uses.modify id (· + 1)
  let mut uses := outputs.foldl count (Array.replicate t.sources.size 0)
  let mut nodes := []
  for n in t.nodes.reverse do
    if isPure n.op && n.result.any (fun id => uses[id]? == some 0) then continue
    uses := n.args.foldl count uses
    nodes := n :: nodes
  return (nodes, uses)

/-- Push an operand, using a reachable copy when available. PUSH0 is
cheaper than a copy on Prague. -/
def get (sources : Array (Option Item)) (stack : List Nat) (id : Nat) : Option Item := do
  let source ← sources[id]?
  if source.bind Item.literal? != some 0 then
    if let some k := (stack.take 16).idxOf? id then
      if h : k < 16 then return .op (.dup ⟨k, h⟩)
  source

/-- An operation and the number of operands it consumes in place.
For a deep last use, exchange the word with the top before pushing
any other operands. -/
structure Choice where
  op : Op
  args : List Nat
  direct : Nat := 0
  exchange : Option (Fin 16) := none

def choose (uses : Array Nat) (stack : List Nat) (op : Op) (args : List Nat) : Choice := Id.run do
  let free (id : Nat) := uses[id]? == some 0
  for skip in [:args.length] do
    let suffix := args.drop skip
    if suffix == stack.take suffix.length && suffix.all free then
      return { op, args, direct := suffix.length }
  if let some last := args.getLast? then
    if free last then
      if let some (k + 1) := (stack.take 17).idxOf? last then
        if h : k < 16 then return { op, args, direct := 1, exchange := some ⟨k, h⟩ }
  return { op, args }

/-- Prefer consuming more operands, then fewer swaps. Only exchange
operands when the operation has a known mirror. -/
def operands (uses : Array Nat) (stack : List Nat) (n : Node) : Choice := Id.run do
  let a := choose uses stack n.op n.args
  if let [x, y] := n.args then
    let mirror := if Rule.commutative n.op then some n.op else Rule.mirror n.op
    if let some op := mirror then
      let b := choose uses stack op [y, x]
      if b.direct > a.direct ||
          (b.direct == a.direct && a.exchange.isSome && b.exchange.isNone) then return b
  return a

/-- Restore the longest suffix that can be made with just SWAP and POP.
The remaining operands are pushes and copies, in reverse stack order. -/
def finish (sources : Array (Option Item)) (stack goal : List Nat)
    (out : Array Item) : Option (Array Item) := do
  if stack == goal then return out
  let mut kept := []
  for id in goal.reverse do
    let some pos := stack.idxOf? id | break
    if kept.contains pos then break
    kept := pos :: kept
  let tail := goal.drop (goal.length - kept.length)
  let mut out := out
  if stack != tail then
    let moves ← Shuffle.synthesis ⟨stack.length, kept⟩
    out := out ++ (moves.map Item.op).toArray
  let mut now := tail
  for id in (goal.take (goal.length - kept.length)).reverse do
    out := out.push (← get sources now id)
    now := id :: now
  return out

def build (b : Block) (inputs : Nat) : Option (Array Item) := do
  let t ← trace b.body inputs
  let halt := match b.exit with
    | .halt op => some (stackEffect op).1
    | _ => none
  let goal := t.outputs.take (halt.getD t.outputs.length)
  let (nodes, counts) := needed t goal
  let mut uses := counts
  let mut stack := List.range inputs
  let mut out := #[]
  for n in nodes do
    for id in n.args do uses := uses.modify id (· - 1)
    let choice := operands uses stack n
    if let some k := choice.exchange then
      stack := Shuffle.exchange (k.val + 1) stack
      out := out.push (.op (.swap k))
    for id in (choice.args.take (choice.args.length - choice.direct)).reverse do
      out := out.push (← get t.sources stack id)
      stack := id :: stack
    out := out.push (.op choice.op)
    stack := stack.drop choice.args.length
    if let some id := n.result then stack := id :: stack
  if let some k := halt then
    -- The halt ignores any deeper words. Preserve any operands already in place.
    for skip in [:k + 1] do
      if goal.drop skip == stack.take (k - skip) then
        for id in (goal.take skip).reverse do
          out := out.push (← get t.sources stack id)
          stack := id :: stack
        return out
    none
  else finish t.sources stack goal out

/-- A proposal must reduce static cost without growing the code,
raising its stack peak or requiring a deeper entry. -/
def fits (fork : Evm.Fork) (before after : Block) : Prop :=
  (itemsCost fork after.body.toList).gas < (itemsCost fork before.body.toList).gas ∧
  itemsBytes after.body ≤ itemsBytes before.body ∧
  (reach after).highest ≤ (reach before).highest ∧
  (reach before).lowest ≤ (reach after).lowest

instance (fork : Evm.Fork) (a b : Block) : Decidable (fits fork a b) := by
  unfold fits
  infer_instance

/-- Keep the original code if a value goes out of reach or the new
schedule does not pay for itself. -/
def block (fork : Evm.Fork) (b : Block) : Block :=
  let moves := b.body.any fun
    | .op (.dup _) | .op (.swap _) | .op .pop => true
    | _ => false
  if moves then
    match build b (-(reach b).lowest).toNat with
    | some body =>
      let candidate := { b with body }
      if fits fork b candidate then candidate else b
    | none => b
  else b

end Omegyu.Compile.Assembly.Schedule
