import Omegyu.Compile.Assembly
import Omegyu.Compile.Assembly.Check.Walk

/-!
# Checking the optimised assembly

`optimise` is about two thousand lines of heuristics that no proof covers.
`optimiseChecked` keeps its output only when `check` relates it to the code
it came from, a translation validation over the meaning of assembly
(`Omegyu/Evm/Asm/Semantics.lean`) whose soundness rests on the check alone:
for an original that never gets stuck and never fails for a short stack,
the programs have exactly the same terminating results with sufficient
steps, and the optimised code never gets stuck. Both
premises are needed: the optimiser drops a `DUPn POP` that fails in the
original when a call leaves fewer words than it declares, and an `ADD POP`
on a procedure's return label, on which the original is stuck.

The check pairs points of the two programs, the atoms where each is
related to the other: their stacks hold the same words and related labels,
and their memory, return data and world are the same.  From each pair, the
optimised code runs to its next jump, conditional jump or halt (`Walk`).
The original runs beside it through the same effects in the same order,
following its own jumps whose targets are labels and its conditional jumps
on literals, to the point that ends as the optimised code does:

* for a jump to a label, the first point with the optimised code's stack
  outside a pending jump to a label. The pair at the target relates
  those stacks. If the original stays at its starting point the rank
  must decrease, ruling out infinite stuttering.
* for a jump to a value of the stack, a jump to the same value;
* for a jump to a word, such as a return label kept in memory, which the
  meaning gets stuck on, a jump to the same word: an original that never
  gets stuck never reaches it;
* for a conditional jump, one on the same condition with the targets
  paired, or on its negation with them exchanged (`truth`);
* for a halt, the same halt on the same operands, a `RETURN` of no bytes
  being a `STOP`.

A label on both stacks pairs its two definitions.  The optimised code must
read no deeper into the stack where the pair starts, when each effect
runs and at the end, and use no value of it as a word before the original
does: so where it fails for a short stack, or gets stuck on a label, the
original does too.

Points are found from the pair of the two starts by a search (`discover`),
then each pair is checked again with every pair it needs among those found
(`closed`); the search itself need not be right.
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Atom Instr Label)

/-- A program as the checker reads it: its atoms, and the first atom that
defines each label. -/
structure Code where
  atoms : Array Atom
  labels : Array (Option Nat)

namespace Code

/-- The program of assembly, with the labels it defines indexed, unless a
label is far above the number of atoms: then none is, which `indexed`
refuses. -/
def of (code : Array Instr) : Code :=
  let atoms := (code.toList.flatMap Instr.atoms).toArray
  let bound := atoms.foldl (init := 0) fun m a =>
    match a with
    | .label l => max m (l + 1)
    | _ => m
  let labels :=
    if bound > 4 * atoms.size + 1024 then #[]
    else atoms.zipIdx.foldl (init := Array.replicate bound none) fun t (a, i) =>
      match a with
      | .label l => if (t[l]?.join).isSome then t else t.set! l (some i)
      | _ => t
  { atoms, labels }

/-- The first atom that defines a label. -/
def target (c : Code) (l : Label) : Option Nat := c.labels[l]?.join

/-- Whether the index of labels is right: each atom it gives defines the
label, and every definition of a label is at or after the one it gives. -/
def indexed (c : Code) : Bool :=
  c.labels.zipIdx.all (fun (e, l) =>
      match e with
      | some i => c.atoms[i]? == some (.label l)
      | none => true) &&
    c.atoms.zipIdx.all fun (a, i) =>
      match a with
      | .label l => (c.target l).any (· ≤ i)
      | _ => true

end Code

/-- The pairs of labels that make two lists of values related, if they are:
the same values, but for labels in the same places. -/
def pairUp : List Sym → List Sym → Option (List (Label × Label))
  | [], [] => some []
  | x :: a, y :: b =>
    match x, y with
    | .label l, .label l' => (pairUp a b).map ((l, l') :: ·)
    | _, _ => if x == y then pairUp a b else none
  | _, _ => none

/-- The values a walk has reached down to `depth` values of the start. -/
def Side.down (s : Side) (depth : Nat) : List Sym :=
  s.top ++ (List.range' s.base (depth - s.base)).map .slot

/-- The pairs of labels that make two stacks related, if they are: read down
to the same depth of the start, the same values but for labels in the same
places. -/
def related (orig opt : Side) : Option (List (Label × Label)) :=
  let depth := max orig.base opt.base
  pairUp (orig.down depth) (opt.down depth)

/-- A halt as its meaning has it: a `RETURN` of no bytes is a `STOP`. -/
def haltForm (o : Op) (args : List Sym) : Op × List Sym :=
  match o, args with
  | .return, [_, size] => if size == .word 0 then (.stop, []) else (o, args)
  | _, _ => (o, args)

/-- Runs the optimised code from a pair to the end of its stretch. -/
def runOpt (c : Code) : Nat → Side → Except String (Side × Ctrl)
  | 0, _ => throw "the optimised code does not end its stretch"
  | fuel + 1, s =>
    match step c.atoms s with
    | .next s => runOpt c fuel s
    | .ctrl s k => return (s, k)
    | .fail why => throw why

/-- Whether a stretch ends in a jump to a label. -/
def Ctrl.toLabel : Ctrl → Bool
  | .jump (.label _) => true
  | _ => false

/-- Preserve the point where both walks branch on a known value.
Skipping the original branch alone would pair unrelated control flow. -/
def Ctrl.literalBranch : Ctrl → Bool
  | .branch _ (.word _) => true
  | _ => false

/-- A jump consumes its destination. Pairing that label with a call's
return address would compare the destination with the continuation. -/
def Code.consumesLabel (c : Code) (s : Side) : Bool :=
  match s.top, c.atoms[s.pc]? with
  | .label _ :: _, some (.op .jump)
  | .label _ :: _, some (.op .jumpi) => true
  | _, _ => false

/-- Runs the original from a pair beside the optimised code's stretch,
through the same effects, following its jumps to labels and its
conditional jumps on literals. For a jump to a label, stop at the first
matching stack without a pending jump destination (`none`). Otherwise,
walk to the end of the original's stretch. -/
def follow (c : Code) (opt : Side) (goal : Ctrl) : Nat → Side →
    Except String (Side × Option Ctrl)
  | 0, _ => throw "the original does not reach the optimised code's end"
  | fuel + 1, s => do
    if goal.toLabel && s.effects.size == opt.effects.size && (related s opt).isSome &&
        !c.consumesLabel s then
      return (s, none)
    match step c.atoms s with
    | .fail why => throw s!"original: {why}"
    | .next s' =>
      if s'.effects.size > s.effects.size then
        unless opt.effects[s.effects.size]? == s'.effects.back? do
          throw s!"effect {s.effects.size} differs: {reprStr s'.effects.back?} at {s.pc}"
      follow c opt goal fuel s'
    | .ctrl s' k =>
      match k with
      | .jump (.label l) =>
        match c.target l with
        | some t => follow c opt goal fuel { s' with pc := t }
        | none => throw s!"original: jump to the undefined label {l}"
      | .branch (.label l) (.word w) =>
        if goal.literalBranch then return (s', some (.branch (.label l) (.word w)))
        else if w = 0 then follow c opt goal fuel s'.next
        else match c.target l with
          | some t => follow c opt goal fuel { s' with pc := t }
          | none => throw s!"original: jump to the undefined label {l}"
      | k => return (s', some k)

/-- The pairs of points that labels in the same places pair. -/
def labelPairs (orig opt : Code) (labels : List (Label × Label)) :
    Except String (List (Nat × Nat)) :=
  labels.mapM fun (l, l') =>
    match orig.target l, opt.target l' with
    | some p, some q => return (p, q)
    | _, _ => throw s!"labels {l} and {l'} on the stacks are not both defined"

/-- The pairs that the ends of two stretches need, the original's at `r`
ending in `rc`, the optimised code's at `o` in `oc`, or why the ends
differ. -/
def finish (orig opt : Code) (o : Side) (oc : Ctrl) (r : Side) (rc : Option Ctrl) :
    Except String (List (Nat × Nat)) := do
  let stacks : Except String (List (Nat × Nat)) :=
    match related r o with
    | some labels => labelPairs orig opt labels
    | none => throw s!"stacks differ at {r.pc} and {o.pc}"
  match oc, rc with
  | .jump (.label l'), none =>
    match opt.target l' with
    | some q' => return (r.pc, q') :: (← stacks)
    | none => throw s!"jump to the undefined label {l'}"
  | .jump t', some (.jump t) =>
    match t, t' with
    | .slot i, .slot j => if i == j then stacks else throw "jumps to different values"
    | _, _ => if t == t' && t.isWord then stacks else throw "jumps to different values"
  | .branch (.label l') c', some (.branch (.label l) c) =>
    let (n, core) := truth c
    let (n', core') := truth c'
    unless core == core' do throw s!"conditions differ at {r.pc} and {o.pc}"
    match orig.target l, opt.target l' with
    | some t, some t' =>
      let pairs := if n == n' then [(t, t'), (r.pc + 1, o.pc + 1)]
        else [(t, o.pc + 1), (r.pc + 1, t')]
      return pairs ++ (← stacks)
    | _, _ => throw "branch to an undefined label"
  | .halt o' a', some (.halt h a) =>
    if haltForm h a == haltForm o' a' then return []
    else throw s!"halts differ at {r.pc} and {o.pc}"
  | _, _ => throw s!"ends differ at {r.pc} and {o.pc}: {reprStr rc} and {reprStr oc}"

/-- Count the chain of unconditional jumps that can leave the original
at its starting point. The bound keeps this computation finite on cycles.
Only the strict decrease checked by `progress` matters for soundness. -/
def distance (opt : Code) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, q =>
    match runOpt opt (opt.atoms.size + 1) { pc := q } with
    | .ok (o, .jump (.label l)) =>
      if o.effects.isEmpty && (related { pc := 0 } o).isSome then
        match opt.target l with
        | some t => distance opt fuel t + 1
        | none => 0
      else 0
    | _ => 0

def rank (opt : Code) (q : Nat) : Nat := distance opt (opt.atoms.size + 1) q

/-- A jump with no corresponding step must move closer to a matching step. -/
def progress (opt : Code) (p q : Nat) (oc : Ctrl) (r : Side) (rc : Option Ctrl) : Bool :=
  match oc, rc with
  -- An undefined target is diagnosed by `finish`.
  | .jump (.label l), none => r.pc != p || (opt.target l).all (fun t => rank opt t < rank opt q)
  | _, _ => true

/-- Checks the stretch from a pair: the pairs it needs, or why it fails. -/
def explore (orig opt : Code) (p q : Nat) : Except String (List (Nat × Nat)) := do
  let (o, oc) ← runOpt opt (opt.atoms.size + 1) { pc := q }
  let (r, rc) ← follow orig o oc (orig.atoms.size + 1) { pc := p }
  unless r.effects.size == o.effects.size do
    throw s!"the original makes {r.effects.size} effects, the optimised code {o.effects.size}"
  unless (o.needs.zip r.needs).all (fun (a, b) => a ≤ b) && o.base ≤ r.base do
    throw "the optimised code reads deeper into the stack"
  unless o.uses.all (fun (j, k) => (r.uses.lookup j).any (· ≤ k)) do
    throw "the optimised code uses a value as a word before the original does"
  unless progress opt p q oc r rc do
    throw "jump without progress in the original"
  finish orig opt o oc r rc

/-- The pairs found: the points of the original each pairs with. -/
abbrev Pairs := Array (List Nat)

/-- Whether two points are paired. -/
def Pairs.has (t : Pairs) (p q : Nat) : Bool := (t[p]?.getD []).contains q

/-- The pairs with one more. -/
def Pairs.add (t : Pairs) (p q : Nat) : Pairs := t.modify p (q :: ·)

/-- Finds the pairs that the stretches from those to visit need, each
checked once. -/
def discover (orig opt : Code) : Nat → List (Nat × Nat) → Pairs → Except String Pairs
  | 0, _, _ => throw "too many pairs"
  | _, [], found => return found
  | fuel + 1, (p, q) :: todo, found => do
    let needed ← (explore orig opt p q).mapError (s!"pair ({p}, {q}): " ++ ·)
    let (found, todo) := needed.foldl (init := (found, todo)) fun (found, todo) (p', q') =>
      if p' < orig.atoms.size && !found.has p' q' then (found.add p' q', (p', q') :: todo)
      else (found, todo)
    discover orig opt fuel todo found

/-- Whether each pair found has its stretch checked with the pairs it needs
among them. -/
def closed (orig opt : Code) (found : Pairs) : Bool :=
  found.zipIdx.all fun (qs, p) => qs.all fun q =>
    match explore orig opt p q with
    | .ok needed => needed.all fun (p', q') => found.has p' q'
    | .error _ => false

/-- The pairs found from the two starts, or why there are none. -/
def search (orig opt : Code) : Except String Pairs := do
  unless orig.indexed && opt.indexed do throw "labels are not indexed"
  let start := (Array.replicate orig.atoms.size []).modify 0 (0 :: ·)
  discover orig opt (4 * (orig.atoms.size + opt.atoms.size) + 16) [(0, 0)] start

/-- Why the optimised code is not checked against the original, or the
pairs that relate them. -/
def relate (code improved : Array Instr) : Except String Pairs :=
  search (.of code) (.of improved)

/-- Whether the optimised code does what the original does: its labels are
indexed, and the pairs found relate the two starts and are closed. -/
def check (code improved : Array Instr) : Bool :=
  let orig := Code.of code
  let opt := Code.of improved
  orig.indexed && opt.indexed &&
    match search orig opt with
    | .ok found => found.has 0 0 && closed orig opt found
    | .error _ => false

end Check

/-- The assembly, improved when `Check.check` relates the improvement to it. -/
def optimiseChecked (code : Array Evm.Instr) (fork : Evm.Fork := .prague) : Array Evm.Instr :=
  let improved := optimise code fork
  if improved != code && Check.check code improved then improved else code

end Omegyu.Compile.Assembly
