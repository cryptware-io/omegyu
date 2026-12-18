import Omegyu.Compile.Assembly.Suffix

/-!
# Block layout

Which blocks remain, the order they are laid out in, which way each
conditional jump points, and which small halting blocks are copied, all
chosen by the objective.

The blocks become a graph (`Graph`), simplified there, then each block
chooses the block it falls into, and the chains of fall-throughs are laid
out from the entry's.  A block falls into at most one block and at most one
block falls into it.  The choices are greedy, Pettis and Hansen's bottom-up
chaining: every edge is priced by what falling through it saves, and edges
are taken from the most valuable down while the source has no fall-through
yet, the target is not fallen into and the chain stays acyclic.  An edge
into a block that can only revert saves no gas that counts.

A conditional jump falls into either target.  Falling into the first
negates the condition: an `ISZERO` more, or one less when the condition
ends in `ISZERO`; `EQ` and `SUB` or `XOR` can exchange roles.  A halting
block no larger than a jump is copied after a block that would otherwise
jump to it, when that pays: this shares the reverts the emitter writes
after a branch without slowing the paths that continue.  A block that is
fallen into merges with its equal only if it is such a halting block, or
if the bytes the merge saves pay for a jump on the paths through it.

The chains whose labels are pushed most often for their bytes are laid out
right after the entry's, the densest first, while they end below offset
256, where a label's push takes a byte less.  Layout never returns more
bytes than it was given.
-/

namespace Omegyu.Compile.Assembly

open Omegyu.Evm (Op Label)

/-- The bytes of blocks but their label pushes, and the number of those. -/
structure Measure where
  fixed : Nat
  references : Nat

/-- The bytes of measured blocks whose label pushes take the width. -/
def Measure.sized (m : Measure) (width : Nat) : Nat := m.fixed + m.references * (width + 1)

/-- Measures blocks: their instructions, `JUMPDEST`s, jumps and halts. -/
def measure (blocks : Array Block) : Measure :=
  let defined := blocks.foldl (fun (s : Std.HashSet Label) b => s.insert b.label) {}
  let pushed := blocks.foldl (fun (s : Std.HashSet Label) b =>
    b.exit.pushed.foldl (·.insert ·) s) {}
  let destinations := pushed.fold (fun n l => if defined.contains l then n + 1 else n) 0
  let own (b : Block) : Nat := itemsBytes b.body + match b.exit with
    | .fall _ => 0
    | _ => 1
  { fixed := blocks.foldl (fun n b => n + own b) destinations
    references := blocks.foldl (fun n b => n + b.exit.pushed.length) 0 }

/-- The fewest bytes that hold every position of the blocks laid out as they
are, when every label's push takes them. -/
def labelWidth (m : Measure) : Nat :=
  if m.sized 1 < 256 then 1 else if m.sized 2 < 65536 then 2 else 3

/-- The cost of a jump that runs: a label's push, `JUMP` and the target's
`JUMPDEST`, whose byte counts when asked. -/
def jumpCost (fork : Evm.Fork) (destination width : Nat) : Cost :=
  let push := fork.isa.base (.push ⟨min width 32, by omega⟩ 0)
  ⟨width + 2 + destination, push + fork.isa.base .jump + fork.isa.base .jumpdest⟩

/-- Whether a block's gas counts. -/
def weightOf (reverts : Std.HashSet Label) (l : Label) : Weight :=
  if reverts.contains l then .uncounted else .counted

/-- The bytes of a block that halts and is no larger than a jump, which a
copy costs. -/
def duplicable (width : Nat) (n : Node) : Option Nat :=
  match n.next with
  | .stop _ | .leave =>
    let bytes := itemsBytes n.body + 1
    if bytes ≤ width + 2 then some bytes else none
  | _ => none

/-- Whether a block may merge with an equal one: no block falls into it as
the blocks were given, or a copy of it costs no more than a jump, or the
bytes it saves pay for a jump. -/
def mergeable (fork : Evm.Fork) (width : Nat) (reverts entered : Std.HashSet Label)
    (l : Label) (n : Node) : Bool :=
  !entered.contains l || (duplicable width n).isSome ||
    let bytes := itemsBytes n.body + match n.next with
      | .stop _ | .leave => 1
      | .cond _ _ => width + 2
      | .call .. => 2 * width + 3
      | .goto _ => 0
    (price fork (weightOf reverts l) (jumpCost fork 1 width)).lt (price fork .uncounted ⟨bytes, 0⟩)

/-- The instructions of a conditional block for one polarity, and what they
cost more than those of the other. -/
structure Polarity where
  body : Array Item
  extra : Cost

/-- The instructions of a block that ends in a conditional jump when it
falls into the jump's second target, as written, and when it falls into
its first, with the condition negated. -/
def polarities (fork : Evm.Fork) (body : Array Item) : Polarity × Polarity :=
  let negation := opCost fork .iszero
  let alt (old new : Op) : Polarity × Polarity :=
    let oldGas := fork.isa.base old
    let newGas := fork.isa.base new
    (⟨body, ⟨0, (oldGas - newGas : Nat)⟩⟩, ⟨body.pop.push (.op new), ⟨0, (newGas - oldGas : Nat)⟩⟩)
  match body.back? with
  | some (.op .iszero) => (⟨body, negation⟩, ⟨body.pop, {}⟩)
  | some (.op .eq) => alt .eq .sub
  | some (.op .sub) => alt .sub .eq
  | some (.op .xor) => alt .xor .eq
  | _ => (⟨body, {}⟩, ⟨body.push (.op .iszero), negation⟩)

/-- The price of a conditional block falling into a target: what its
condition costs for that polarity more than for the other, and the
`JUMPDEST` gas of the other target, which is jumped to. -/
def fallPrice (fork : Evm.Fork) (reverts : Std.HashSet Label) (a : Label) (n : Node)
    (x : Label) : Price :=
  match n.next with
  | .cond t f =>
    let (asWritten, negated) := polarities fork n.body
    let (chosen, other) := if x == f then (asWritten, t) else (negated, f)
    price fork (weightOf reverts a) chosen.extra +
      price fork (weightOf reverts other) ⟨0, fork.isa.base .jumpdest⟩
  | _ => ⟨0, 0⟩

/-- The fall-through choices made so far. -/
structure Chains where
  /-- Each block that falls through, the block it falls into. -/
  links : Std.HashMap Label Label := {}
  /-- The blocks fallen into. -/
  fallen : Std.HashSet Label := {}
  /-- The last block of each chain, its first block. -/
  heads : Std.HashMap Label Label := {}
  /-- The first block of each chain, its last block. -/
  tails : Std.HashMap Label Label := {}
  /-- The labels of copies of halting blocks, the label copied. -/
  copies : Std.HashMap Label Label := {}
  /-- The conditional jumps whose first choice was taken. -/
  waiting : Std.HashSet Label := {}
  /-- Above every label: the block that layout adds after a block of label
  `l`, a copy or a jump, is labelled `base + l`. -/
  base : Label

namespace Chains

/-- The label of the block that layout adds after a block. -/
def added (c : Chains) (l : Label) : Label := c.base + l

/-- Makes a block, the last of its chain, fall into another, the first of
its chain. -/
def link (c : Chains) (a x : Label) : Chains :=
  let first := c.heads.getD a a
  let final := c.tails.getD x x
  { c with
    links := c.links.insert a x
    fallen := c.fallen.insert x
    tails := c.tails.insert first final
    heads := c.heads.insert final first }

/-- Makes a block fall into a new copy of a halting block. -/
def copy (c : Chains) (a x : Label) : Chains :=
  { c with copies := c.copies.insert (c.added a) x }.link a (c.added a)

end Chains

/-- An edge that may fall through, and what that saves by the objective. -/
structure Edge where
  source : Label
  target : Label
  saving : Int

/-- The edges of the graph, the most valuable first, ties in the depth-first
order of their source, then of their target. -/
def edges (fork : Evm.Fork) (width : Nat) (g : Graph) (reverts : Std.HashSet Label) : List Edge :=
  let rank : Std.HashMap Label Nat := g.order.zipIdx.foldl (fun m (l, i) => m.insert l i) {}
  let jump (w : Weight) : Int := (price fork w (jumpCost fork 0 width)).value
  let edgesOf (a : Label) : List Edge :=
    match g.nodes[a]? with
    | some ⟨_, .goto b⟩ => [⟨a, b, jump (weightOf reverts b)⟩]
    | some n@⟨_, .cond t f⟩ =>
      (if t == f then [f] else [f, t]).map fun x =>
        ⟨a, x, jump .counted - (fallPrice fork reverts a n x).value⟩
    | _ => []
  let all := g.order.toList.flatMap edgesOf
  let r (l : Label) : Nat := rank.getD l g.order.size
  all.mergeSort fun d e =>
    d.saving > e.saving || (d.saving == e.saving &&
      (r d.source < r e.source || (r d.source == r e.source && r d.target ≤ r e.target)))

/-- Takes an edge as a fall-through when its target is free; otherwise
copies the target, or waits for the source's other edge, by the objective. -/
def place (fork : Evm.Fork) (width : Nat) (g : Graph) (reverts : Std.HashSet Label)
    (c : Chains) (e : Edge) : Chains :=
  let a := e.source
  let x := e.target
  let free (d : Label) : Bool :=
    d != g.entry && !c.fallen.contains d && c.heads.getD a a != d && g.nodes.contains d
  let copyBytes (d : Label) : Option Nat := g.nodes[d]?.bind (duplicable width)
  let copyPrice (n : Node) (d : Label) : Option (Price × Label) :=
    (copyBytes d).map fun bytes => (fallPrice fork reverts a n d + price fork .counted ⟨bytes, 0⟩, d)
  let lower (p q : Price × Label) : Price × Label :=
    if q.1.lt p.1 || (q.1 == p.1 && q.2 < p.2) then q else p
  let wait := { c with waiting := c.waiting.insert a }
  if c.links.contains a then c
  else if free x then c.link a x
  else match g.nodes[a]? with
    | some ⟨_, .goto _⟩ =>
      match copyBytes x with
      | some bytes =>
        if (price fork .counted ⟨bytes, 0⟩).lt (price fork (weightOf reverts x) (jumpCost fork 0 width))
        then c.copy a x else c
      | none => c
    | some n@⟨_, .cond t f⟩ =>
      let y := if x == f then t else f
      if c.waiting.contains a then
        match [copyPrice n x, copyPrice n y].filterMap id with
        | [] => c
        | o :: os => c.copy a (os.foldl lower o).2
      else match copyPrice n x with
        | some (copied, _) =>
          if !free y || copied.lt (fallPrice fork reverts a n y) then c.copy a x else wait
        | none => wait
    | _ => c

/-- The blocks of the chains, each chain's in order, the entry's first. -/
def emit (fork : Evm.Fork) (g : Graph) (c : Chains) : Array (Array Block) := Id.run do
  let original (l : Label) : Label := c.copies.getD l l
  let mut chains : Array (Array Block) := #[]
  for h in g.order do
    if c.fallen.contains h then continue
    let mut chain : Array Block := #[]
    let mut cursor : Option Label := some h
    for _ in [0:g.order.size + c.copies.size + 1] do
      let some l := cursor | break
      cursor := c.links[l]?
      let some n := g.nodes[original l]? | continue
      let falls := c.links[l]?
      match n.next with
      | .stop o => chain := chain.push ⟨l, n.body, .halt o⟩
      | .call e b t g => chain := chain.push ⟨l, n.body, .call e b t g⟩
      | .leave => chain := chain.push ⟨l, n.body, .leave⟩
      | .goto b =>
        match falls with
        | some d =>
          if original d == b then chain := chain.push ⟨l, n.body, .fall d⟩
          else chain := chain.push ⟨l, n.body, .jump b⟩
        | none => chain := chain.push ⟨l, n.body, .jump b⟩
      | .cond t f =>
        let (asWritten, negated) := polarities fork n.body
        match falls with
        | some d =>
          if original d == f then chain := chain.push ⟨l, asWritten.body, .branch t d⟩
          else if original d == t then chain := chain.push ⟨l, negated.body, .branch f d⟩
          else chain := chain ++ #[⟨l, n.body, .branch t (c.added l)⟩, ⟨c.added l, #[], .jump f⟩]
        | none => chain := chain ++ #[⟨l, n.body, .branch t (c.added l)⟩, ⟨c.added l, #[], .jump f⟩]
    chains := chains.push chain
  return chains

/-- Orders chains, the entry's first: those whose labels are pushed most
often for their bytes follow it, the densest first, while they end below
offset 256; the others keep their order. -/
def low (width : Nat) (chains : Array (Array Block)) : Array Block := Id.run do
  let some entry := chains[0]? | return #[]
  let rest := chains.extract 1 chains.size
  let count (m : Std.HashMap Label Nat) (l : Label) := m.insert l (m.getD l 0 + 1)
  let pushes : Std.HashMap Label Nat := chains.foldl (init := {}) fun m chain =>
    chain.foldl (init := m) fun m b => b.exit.pushed.foldl count m
  let pushed (b : Block) : Nat := pushes.getD b.label 0
  let bytes (chain : Array Block) : Nat := chain.foldl (init := 0) fun n b =>
    n + itemsBytes b.body + (if pushed b > 0 then 1 else 0) + b.exit.pushed.length * (width + 1) +
      match b.exit with
      | .fall _ => 0
      | _ => 1
  let value (chain : Array Block) : Nat := chain.foldl (fun n b => n + pushed b) 0
  let candidates := (rest.zipIdx.toList.filterMap fun (chain, k) =>
    let gain := value chain
    if gain > 0 then some (gain, max 1 (bytes chain), k) else none).mergeSort
    fun (g, s, k) (g', s', k') => g * s' > g' * s || (g * s' == g' * s && k ≤ k')
  let mut filled := bytes entry
  let mut moved : Array Nat := #[]
  for (_, _, k) in candidates do
    let size := bytes rest[k]!
    if filled + size ≤ 256 then
      moved := moved.push k
      filled := filled + size
  let mut out := entry
  for k in moved do out := out ++ rest[k]!
  for (chain, k) in rest.zipIdx do
    if !moved.contains k then out := out ++ chain
  return out

/-- Lays out blocks, the first of which is the entry. -/
def layout (fork : Evm.Fork) (blocks : Array Block) : Array Block :=
  match fromBlocks blocks with
  | none => blocks
  | some reached =>
    let width := labelWidth (measure blocks)
    let entered := blocks.foldl (init := ({} : Std.HashSet Label)) fun s b =>
      match b.exit with
      | .fall l | .branch _ l => s.insert l
      | _ => s
    let (decided, _) := decide reached
    let (threaded, _) := thread decided
    let (merged, _) := merge (mergeable fork width (reverting threaded.nodes) entered) threaded
    let (joined, _) := concatenate merged
    let top := joined.nodes.fold (fun m l _ => max m l) 0 + 1
    let (graph, _) := share width (reverting joined.nodes) top joined
    let reverts := reverting graph.nodes
    let base := graph.nodes.fold (fun m l _ => max m l) 0 + 1
    let chains := (edges fork width graph reverts).foldl (place fork width graph reverts) { base }
    let out := low width (emit fork graph chains)
    if blocksBytes out > blocksBytes blocks then blocks else out

end Omegyu.Compile.Assembly
