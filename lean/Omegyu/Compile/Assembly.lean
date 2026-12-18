import Omegyu.Compile.Assembly.Layout
import Omegyu.Compile.Assembly.Peephole
import Omegyu.Compile.Assembly.Schedule

/-!
# Assembly, improved

Rewrites of assembly that keep what it does, as the reference compiler's
assembly stage makes them: the code is cut into blocks (`Block`), then
rounds of the peephole rules (`Rule`, `Peephole`) and of the layout
(`Graph`, `Suffix`, `Layout`) alternate until one changes nothing or makes
the code longer, at most six times. Finally, wide literals take shorter
forms and the scheduler rebuilds stack operands for whole blocks. It
requires a strict saving in base gas with no increase in stack demand
or estimated bytes. The last comparison uses actual encoded sizes.

Code is improved only when every path is known, which `Block.cut` checks,
and when no path takes a word the stack does not hold or holds more than
1024 (`Stack`); otherwise it is returned as it is, and so is improved code
that would be longer.  What code does on any input is kept, but its gas,
which `GAS` reads.

A push of the end of the code (`Instr.pushEnd`) is a word the passes do
not know: they move, copy and drop it as any push, never fold it, and
assembly chooses its width once the code is laid out.
-/

namespace Omegyu.Compile.Assembly

open Omegyu.Evm (Instr Label)

/-- The peephole rules, in the order they are tried at a site. -/
def rules : List Rule := Rule.values ++ Rule.stack

/-- Materialize graph facts before mapping over the blocks. Returning a
function of the label here makes Lean recompute both traversals for each
application of that function. -/
structure Contexts where
  fork : Evm.Fork
  reverts : Std.HashSet Label
  entries : Option (Std.HashMap Label (Nat × Nat))

def contexts (fork : Evm.Fork) (blocks : Array Block) : Contexts :=
  let reverts := match fromBlocks blocks with
    | some g => reverting g.nodes
    | none => {}
  ⟨fork, reverts, heights blocks⟩

def Contexts.get (facts : Contexts) (l : Label) : Context :=
  { fork := facts.fork
    weight := if facts.reverts.contains l then .uncounted else .counted
    entry := (facts.entries.bind (·[l]?)).map (·.2) }

/-- Every block rewritten by rules. -/
def peephole (fork : Evm.Fork) (rules : List Rule) (blocks : Array Block) : Array Block :=
  let indexed := Rules.of rules
  let context := contexts fork blocks
  blocks.map fun b => (rewrite indexed (context.get b.label) b).1

/-- Keep track of literal and code-end pushes still reachable by DUP.
Track one extra word for SWAP16. Forget
deeper words and values produced by operations. An unknown value can
never match a push. Validate these choices with the rest of the block. -/
def reuse (b : Block) : Block := Id.run do
  let mut live : List (Option Item) := []
  let mut out := #[]
  for i in b.body do
    let mut replacement := i
    if i.isPush then
      if i.literal? != some 0 then
        if let some k := live.idxOf? (some i) then
          if h : k < 16 then replacement := .op (.dup ⟨k, h⟩)
      live := some i :: live.take 16
    else
      match i with
      | .op (.dup n) => live := live[n.val]?.join :: live.take 16
      | .op (.swap n) =>
        let k := n.val + 1
        let tail := live.drop 1
        let middle := tail.take n.val
        live := live[k]?.join :: (middle ++ List.replicate (n.val - middle.length) none ++
          live.head?.join :: tail.drop k)
      | _ =>
        let (takes, leaves) := i.effect
        live := List.replicate leaves none ++ (live.drop takes).take (17 - leaves)
    out := out.push replacement
  return { b with body := out }

/-- The most rounds of rewrites and layout. -/
def rounds : Nat := 6

/-- Rounds of rewrites and layout, until one changes nothing or makes the
code longer. -/
def improve (fork : Evm.Fork) : Nat → Array Block → Array Block
  | 0, blocks => blocks
  | n + 1, blocks =>
    let next := renumber (layout fork ((peephole fork rules blocks).map reuse))
    if next == blocks || blocksBytes next > blocksBytes blocks then blocks
    else improve fork n next

/-- Compare actual image sizes after resolving labels and code offsets.
An unresolved candidate cannot displace a valid image. -/
def noLarger (original candidate : Array Instr) : Array Instr :=
  match Evm.codeSize candidate, Evm.codeSize original with
  | .ok n, .ok m => if n ≤ m then candidate else original
  | _, _ => original

/-- The assembly, improved. -/
def optimise (code : Array Instr) (fork : Evm.Fork := .prague) : Array Instr :=
  match cut code with
  | none => code
  | some blocks =>
    if (heights blocks).isNone then code
    else
      let improved := improve fork rounds (renumber blocks)
      let compact := peephole fork [Rule.compact fork, Rule.nearby] improved
      let base := toCode compact
      let out := toCode (compact.map (Schedule.block fork))
      noLarger code (if out == base then base else noLarger base out)

end Omegyu.Compile.Assembly
