import Omegyu.Compile.Assembly.Graph

/-!
# Shared ends

Cross-jumping: blocks that can only revert and end in the same
instructions and the same exit keep what comes before, and go to one block
that holds those instructions and the exit.  Every block but one that
falls into it pays a jump, and the shared block a `JUMPDEST`; a path that
can only revert pays no gas the objective counts, so only those ends are
shared, when the bytes they save pay for the jumps.  Ends are compared up
to 32 instructions.
-/

namespace Omegyu.Compile.Assembly

open Omegyu.Evm (Op Label)

/-- An end that blocks share: its instructions, its exit, their bytes, and
the blocks that end in it, in depth-first order. -/
structure Tail where
  ops : Array Item
  next : Next
  bytes : Nat
  sites : List Label

/-- The bytes that sharing an end saves, by the bytes of a label's push:
what each block but one no longer holds, less its jump and the shared
block's `JUMPDEST`. -/
def Tail.saving (width : Nat) (t : Tail) (sites : Nat) : Int :=
  (sites - 1 : Int) * (t.bytes - (width + 2 : Int)) - 1

/-- Shares the ends of reverting blocks where that saves bytes; new blocks
take labels from `fresh` on.  Returns the number of ends shared. -/
def share (width : Nat) (reverts : Std.HashSet Label) (fresh : Label) (g : Graph) :
    Graph × Nat := Id.run do
  let mut found : Std.HashMap (Next × Array Item) (List Label) := {}
  let mut keys : Array (Next × Array Item) := #[]
  for l in g.order do
    let some n := g.nodes[l]? | continue
    if !reverts.contains l then continue
    match n.next with
    | .cond _ _ | .call .. => continue
    | _ => pure ()
    for k in [1:min 32 n.body.size + 1] do
      let key := (n.next, n.body.extract (n.body.size - k) n.body.size)
      match found[key]? with
      | some sites => found := found.insert key (l :: sites)
      | none =>
        found := found.insert key [l]
        keys := keys.push key
  let exitBytes : Next → Nat
    | .stop _ | .leave => 1
    | _ => width + 2
  let tails := keys.filterMap fun key =>
    let sites := (found.getD key []).reverse
    let t : Tail := ⟨key.2, key.1, itemsBytes key.2 + exitBytes key.1, sites⟩
    if sites.length ≥ 2 && t.saving width sites.length > 0 then some t else none
  let ordered := tails.toList.mergeSort fun a b =>
    let (x, y) := (a.saving width a.sites.length, b.saving width b.sites.length)
    x > y || (x == y && a.ops.size > b.ops.size)
  let mut used : Std.HashSet Label := {}
  let mut nodes := g.nodes
  let mut label := fresh
  let mut shared := 0
  for t in ordered do
    let sites := t.sites.filter (!used.contains ·)
    if sites.length < 2 || t.saving width sites.length ≤ 0 then continue
    for s in sites do
      let some n := nodes[s]? | continue
      nodes := nodes.insert s ⟨n.body.extract 0 (n.body.size - t.ops.size), .goto label⟩
      used := used.insert s
    nodes := nodes.insert label ⟨t.ops, t.next⟩
    label := label + 1
    shared := shared + 1
  return (if shared == 0 then g else reachable g.entry nodes, shared)

end Omegyu.Compile.Assembly
