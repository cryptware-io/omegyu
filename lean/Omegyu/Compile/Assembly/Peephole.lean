import Omegyu.Compile.Assembly.Rule
import Omegyu.Compile.Assembly.Stack

/-!
# The peephole pass

The rules of `Rule` applied to a block, to a fixed point, never across its
boundary: a block starts where a jump may land.  A block is read once,
left to right, onto a stack of finished instructions.  Each instruction
read is tried with the configured windows of instructions that end with
it, and a run of `SWAPn` and `POP` with the instruction that ends it.  A
rewrite that the objective prefers puts its replacement back in front of
the instructions still to read, so that they meet those before them again.
Every rewrite lowers the block's price, so the pass ends; a bound on its
steps ends it in any case, with what it rewrote so far.

A rewrite may raise the stack within a block only as far as the block has
been before, or, when the highest stack the block is entered with is
known, up to the stack's limit.
-/

namespace Omegyu.Compile.Assembly

open Omegyu.Evm (Op)

/-- What the pass knows of a block from the others. -/
structure Context where
  fork : Evm.Fork := .prague
  weight : Weight := .counted
  /-- The highest stack the block is entered with, if known. -/
  entry : Option Nat := none

/-- A finished instruction, with the stack height after it and the highest
the block reaches up to it, both counted from the block's entry. -/
structure Entry where
  item : Item
  height : Int
  peak : Int

/-- Adds an instruction to the finished ones. -/
def Entry.push (i : Item) (finished : List Entry) : List Entry :=
  let (before, below) := match finished with
    | e :: _ => (e.height, e.peak)
    | [] => ((0 : Int), (0 : Int))
  let (pops, pushes) := i.effect
  let after := before - pops + pushes
  { item := i, height := after, peak := max below after } :: finished

/-- Whether an item is a `SWAPn` or a `POP`. -/
def shuffles (i : Item) : Bool := i.op?.any Shuffle.isShuffle

/-- The highest instructions take the stack above where they start. -/
def rise (ops : List Item) : Int := Id.run do
  let mut height : Int := 0
  let mut highest : Int := 0
  for i in ops do
    let (pops, pushes) := i.effect
    height := height - pops + pushes
    highest := max highest height
  return highest

/-- How much higher the stack may go than where the finished instructions
leave it: as high as it has been in the block, or up to the limit from the
highest entry. -/
def room (entry : Option Nat) (finished : List Entry) : Nat :=
  let (height, highest) := match finished with
    | e :: _ => (e.height, e.peak)
    | [] => ((0 : Int), (0 : Int))
  let limit : Int := match entry with
    | some h => stackItems - h - height
    | none => 0
  (max (highest - height) limit).toNat

/-- What a site's instructions and the halt that ends them cost. -/
def siteCost (fork : Evm.Fork) (site : Site) : Cost :=
  itemsCost fork site.ops + match site.ending with
    | .ended (.halt h) => opCost fork h
    | _ => {}

/-- The block's exit after a rewrite that kept what follows the
instructions: more of them, or an exit to the same labels. -/
def compatible (exit : Exit) : Ending → Ending → Option Exit
  | .continued, .continued => some exit
  | .ended old, .ended new => if old.targets == new.targets then some new else none
  | _, _ => none

/-- A rewrite chosen at the top of the finished instructions: how many it
takes back, their replacement, the block's exit after it and the rule. -/
structure Firing where
  taken : Nat
  replacement : List Item
  exit : Exit
  rule : String

/-- Index the tests independently of the window sizes so that a rule
covering many sizes checks the last instruction just once. -/
structure Rules where
  windows : List ((Ending → Item → Bool) × List (Nat × Rule))
  runs : List Rule

def Rules.of (rules : List Rule) : Rules where
  windows := rules.filterMap fun r => match r.shape with
    | .window sizes test => some (test, sizes.map (·, r))
    | .run => none
  runs := rules.filter fun r => match r.shape with
    | .run => true
    | _ => false

/-- The rewrite a rule proposes for a site, when the objective prefers it
and the stack has room for it. -/
def attempt (context : Context) (exit : Exit) (k : Nat) (site : Site) (r : Rule) :
    Option Firing := do
  let proposed ← r.rewrite site
  let exit' ← compatible exit site.ending proposed.ending
  let old := price context.fork context.weight (siteCost context.fork site)
  let new := price context.fork context.weight (siteCost context.fork proposed)
  guard (better new old && rise proposed.ops ≤ max (site.room : Int) (rise site.ops))
  return ⟨k, proposed.ops, exit', r.name⟩

/-- The first rewrite of the top `k` finished instructions by rules. -/
def firing (context : Context) (k : Nat) (rules : List Rule) (exit : Exit) (ending : Ending)
    (finished : List Entry) : Option Firing :=
  let site : Site :=
    { ops := (finished.take k).reverse.map (·.item), ending
      room := room context.entry (finished.drop k), weight := context.weight }
  rules.findSome? (attempt context exit k site)

/-- The first rewrite of a window ending at the top of the finished
instructions, the shortest windows first. -/
def windowAt (rules : Rules) (context : Context) (exit : Exit) (ending : Ending) :
    List Entry → Option Firing
  | [] => none
  | finished@(top :: _) =>
    let sites := rules.windows.flatMap fun (test, sizes) =>
      if test ending top.item then sizes else []
    -- Stable sort keeps the rule priority for windows of equal size.
    (sites.mergeSort fun a b => a.1 ≤ b.1).findSome? fun (k, r) =>
      if (finished.drop (k - 1)).isEmpty then none
      else firing context k [r] exit ending finished

/-- The rewrite of the run of `SWAPn` and `POP` at the top of the finished
instructions, if it has two or more. -/
def runAt (rules : Rules) (context : Context) (exit : Exit) (ending : Ending)
    (finished : List Entry) : Option Firing :=
  let count := (finished.takeWhile (shuffles ·.item)).length
  if count < 2 then none else firing context count rules.runs exit ending finished

/-- Reads the instructions still to read onto the finished ones, rewriting
where a rule fires; the instructions, the exit and the rules that fired. -/
def scan (rules : Rules) (context : Context) :
    Nat → List Entry → List Item → Exit → List String → List Item × Exit × List String
  | 0, finished, todo, exit, fired => (finished.reverse.map (·.item) ++ todo, exit, fired)
  | fuel + 1, finished, todo, exit, fired =>
    let resume (f : Firing) (finished : List Entry) (todo : List Item) :=
      scan rules context fuel (finished.drop f.taken) (f.replacement ++ todo) f.exit
        (f.rule :: fired)
    match todo with
    | i :: rest =>
      let run := if shuffles i then none
        else runAt rules context exit .continued finished
      match run with
      | some f => resume f finished todo
      | none =>
        let finished' := Entry.push i finished
        let ending := if rest.isEmpty then .ended exit else .continued
        match windowAt rules context exit ending finished' with
        | some f => resume f finished' rest
        | none => scan rules context fuel finished' rest exit fired
    | [] =>
      let ended : Ending := .ended exit
      match (runAt rules context exit ended finished).orElse
          fun _ => windowAt rules context exit ended finished with
      | some f => resume f finished []
      | none => (finished.reverse.map (·.item), exit, fired)

/-- Rewrites a block with rules to a fixed point, in what the pass knows of
it; the names of the rules that fired. -/
def rewrite (rules : Rules) (context : Context) (b : Block) : Block × List String :=
  let fuel := 16 * (b.body.size + 4)
  let (ops, exit, fired) := scan rules context fuel [] b.body.toList b.exit []
  if fired.isEmpty then (b, []) else ({ b with body := ops.toArray, exit }, fired.reverse)

end Omegyu.Compile.Assembly
