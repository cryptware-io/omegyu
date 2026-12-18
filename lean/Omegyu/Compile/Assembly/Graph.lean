import Std.Data.HashSet
import Omegyu.Compile.Assembly.Block

/-!
# Blocks as a graph

Blocks by label, each with its instructions and its successors, before an
order is chosen for them, and the passes that simplify it first: blocks
that the entry does not reach go, a conditional jump on a literal becomes
a jump, jumps to blocks that only jump are threaded, identical blocks
merge, and a block that only one jump reaches joins the block that jumps to
it.  And the blocks every path from which reverts, whose gas the objective
does not count.
-/

namespace Omegyu.Compile.Assembly

open Omegyu.Evm (Op Label)

/-- Where control goes after a block, whatever the order of the blocks. -/
inductive Next where
  /-- To the block of the label. -/
  | goto (target : Label)
  /-- To `taken` if the word on top is not zero, to `fallen` if it is. -/
  | cond (taken fallen : Label)
  /-- Nowhere: the instruction halts. -/
  | stop (op : Op)
  /-- To the procedure at `entry`, then, when it returns, to `back`. -/
  | call (entry back : Label) (takes leaves : Nat)
  /-- Back from a procedure to the block of a call's return. -/
  | leave
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Next

/-- The labels control may go to, the second target of a branch first, the
return of a call before its procedure.  A return goes back to the return
of a call, which the call counts. -/
def successors : Next → List Label
  | goto l => [l]
  | cond t f => [f, t]
  | call e b _ _ => [b, e]
  | stop _ | leave => []

/-- The successors renamed. -/
def relabel (f : Label → Label) : Next → Next
  | goto l => goto (f l)
  | cond t n => cond (f t) (f n)
  | stop o => stop o
  | call e b t g => call (f e) (f b) t g
  | leave => leave

end Next

/-- A block without its label: its instructions and its successors. -/
structure Node where
  body : Array Item
  next : Next
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Blocks reachable from an entry. -/
structure Graph where
  entry : Label
  nodes : Std.HashMap Label Node
  /-- The labels in depth-first preorder from the entry, the second target of
  a branch first. -/
  order : Array Label

/-- Where an exit goes. -/
def Exit.next : Exit → Next
  | .jump l | .fall l => .goto l
  | .branch t f => .cond t f
  | .halt o => .stop o
  | .call e b t g => .call e b t g
  | .leave => .leave

/-- The nodes that the entry reaches, in depth-first preorder. -/
def reachable (entry : Label) (nodes : Std.HashMap Label Node) : Graph := Id.run do
  let mut todo := [entry]
  let mut seen : Std.HashSet Label := {}
  let mut order : Array Label := #[]
  let mut kept : Std.HashMap Label Node := {}
  for _ in [0:2 * nodes.size + 2] do
    match todo with
    | [] => break
    | l :: rest =>
      todo := rest
      if seen.contains l then continue
      if let some n := nodes[l]? then
        seen := seen.insert l
        order := order.push l
        kept := kept.insert l n
        todo := n.next.successors ++ todo
  return { entry, nodes := kept, order }

/-- The graph of blocks whose first is the entry. -/
def fromBlocks (blocks : Array Block) : Option Graph := do
  let first ← blocks[0]?
  let nodes := blocks.foldl (fun (m : Std.HashMap Label Node) b =>
    m.insert b.label ⟨b.body, b.exit.next⟩) {}
  guard (nodes.size == blocks.size)
  return reachable first.label nodes

/-- The graph with each conditional jump whose condition is a literal pushed
last made a jump, the literal dropped, and the number of them. -/
def decide (g : Graph) : Graph × Nat :=
  let (nodes, count) := g.nodes.fold (init := (({} : Std.HashMap Label Node), 0))
    fun (m, count) l n =>
      match n.next, n.body.back?.bind Item.literal? with
      | .cond t f, some v =>
        (m.insert l ⟨n.body.pop, .goto (if v == 0 then f else t)⟩, count + 1)
      | _, _ => (m.insert l n, count)
  (reachable g.entry nodes, count)

/-- Each label of a block that only jumps, the label of the block that a
chain of such blocks leads to; a cycle of them, an endless loop, stays. -/
def threads (g : Graph) : Std.HashMap Label Label := Id.run do
  let jumps : Std.HashMap Label Label := g.nodes.fold (init := {}) fun m l n =>
    match n.next with
    | .goto t => if n.body.isEmpty then m.insert l t else m
    | _ => m
  let mut final : Std.HashMap Label Label := {}
  for l in g.order do
    if !jumps.contains l || final.contains l then continue
    let mut path : Array Label := #[]
    let mut current := l
    for _ in [0:jumps.size + 1] do
      if let some r := final[current]? then
        for p in path do final := final.insert p r
        break
      if path.contains current then
        let into := path.takeWhile (· != current)
        for p in into do final := final.insert p current
        for p in path.extract into.size path.size do final := final.insert p p
        break
      match jumps[current]? with
      | some t =>
        path := path.push current
        current := t
      | none =>
        for p in path do final := final.insert p current
        break
  return final

/-- The graph with each jump to a block that only jumps threaded to where
the chain leads, and the number of blocks removed. -/
def thread (g : Graph) : Graph × Nat :=
  let final := threads g
  let resolve (l : Label) : Label := final.getD l l
  let kept := g.nodes.fold (init := ({} : Std.HashMap Label Node)) fun m l n =>
    if resolve l == l then m.insert l { n with next := n.next.relabel resolve } else m
  let threaded := reachable (resolve g.entry) kept
  (threaded, g.nodes.size - kept.size)

/-- Merges the blocks that `mergeable` allows and that have equal
instructions and equal successors, to a fixed point: merging two blocks can
make the blocks that reach them equal.  The entry stays, then the smaller
label.  Returns the number of blocks merged. -/
def merge (mergeable : Label → Node → Bool) (g : Graph) : Graph × Nat := Id.run do
  let mut alias : Std.HashMap Label Label := {}
  let bound := g.nodes.size + 1
  let find (alias : Std.HashMap Label Label) (l : Label) : Label := Id.run do
    let mut here := l
    for _ in [0:bound] do
      match alias[here]? with
      | some k => here := k
      | none => break
    return here
  -- The entry first, then the smaller label.
  let before (a b : Label) : Bool := (a == g.entry || a < b) && b != g.entry
  for _ in [0:bound] do
    let mut table : Std.HashMap Node Label := {}
    let mut changed := false
    for l in g.order.reverse do
      if alias.contains l then continue
      let some n := g.nodes[l]? | continue
      if !mergeable l n then continue
      let key := { n with next := n.next.relabel (find alias) }
      match table[key]? with
      | some k =>
        let (keep, gone) := if before l k then (l, k) else (k, l)
        alias := alias.insert gone keep
        table := table.insert key keep
        changed := true
      | none => table := table.insert key l
    if !changed then break
  let renamed := g.nodes.fold (init := ({} : Std.HashMap Label Node)) fun m l n =>
    if alias.contains l then m else m.insert l { n with next := n.next.relabel (find alias) }
  return (reachable g.entry renamed, alias.size)

/-- Joins each block that only one jump or fall reaches to the block that
goes to it, which then ends as it did; returns the number joined. -/
def concatenate (g : Graph) : Graph × Nat := Id.run do
  let preds : Std.HashMap Label Nat := g.order.foldl (init := {}) fun m l =>
    match g.nodes[l]? with
    | some n => n.next.successors.foldl (fun m s => m.insert s (m.getD s 0 + 1)) m
    | none => m
  let mut nodes := g.nodes
  let mut joined := 0
  for l in g.order do
    let some first := nodes[l]? | continue
    let mut n := first
    for _ in [0:g.nodes.size] do
      match n.next with
      | .goto b =>
        if b == l || b == g.entry || preds.getD b 0 != 1 then break
        let some m := nodes[b]? | break
        n := ⟨n.body ++ m.body, m.next⟩
        nodes := nodes.erase b
        joined := joined + 1
      | _ => break
    nodes := nodes.insert l n
  return (reachable g.entry nodes, joined)

/-- The blocks every path from which ends in `REVERT` or `INVALID`.  A loop
that may not end is not among them. -/
def reverting (nodes : Std.HashMap Label Node) : Std.HashSet Label := Id.run do
  let distinct (n : Node) : List Label := n.next.successors.eraseDups
  let mut remaining : Std.HashMap Label Nat := {}
  let mut preds : Std.HashMap Label (List Label) := {}
  let mut todo : List Label := []
  let mut done : Std.HashSet Label := {}
  for (l, n) in nodes.toList do
    remaining := remaining.insert l (distinct n).length
    for s in distinct n do preds := preds.insert s (l :: preds.getD s [])
    match n.next with
    | .stop .revert | .stop .invalid =>
      todo := l :: todo
      done := done.insert l
    | _ => pure ()
  for _ in [0:nodes.size + 1] do
    match todo with
    | [] => break
    | l :: rest =>
      todo := rest
      for p in preds.getD l [] do
        match remaining[p]? with
        | some 1 =>
          remaining := remaining.insert p 0
          done := done.insert p
          todo := p :: todo
        | some k => if k > 1 then remaining := remaining.insert p (k - 1)
        | none => pure ()
  return done

end Omegyu.Compile.Assembly
