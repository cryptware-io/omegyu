import Omegyu.Compile.Assembly.Block
import Omegyu.Compile.Assembly.Shuffle

/-!
# Peephole rules

Named rewrites of a few consecutive instructions of a block, which may look
at how the block ends, kept as data: the rules on values (conditions of
conditional jumps, operations whose operands are exchanged, operations on
literals, a return of no data) and the rules on the stack (words pushed or
copied and dropped at once, exchanges undone, runs of `SWAPn` and `POP`,
copies of pushed and of stored words, the clean-up before a halt), and
the shorter forms of wide literals.

A rule proposes; the peephole pass applies a proposal only when the
objective prefers it and the stack has room for it.  Every rule keeps what
the instructions compute on every stack: the words they leave, the memory
and storage they write, how the block leaves.
-/

namespace Omegyu.Compile.Assembly

open Omegyu.Evm (Op)

/-- What follows the instructions of a site: more, or the block's exit. -/
inductive Ending where
  | continued
  | ended (exit : Exit)
  deriving DecidableEq, Repr, Inhabited

/-- Consecutive instructions of a block that a rule may rewrite. -/
structure Site where
  ops : List Item
  ending : Ending
  /-- How much higher than where the instructions start the stack may go. -/
  room : Nat := 0
  weight : Weight := .counted
  deriving DecidableEq, Repr, Inhabited

/-- Which sites a rule is offered. -/
inductive Shape where
  /-- Every window of consecutive instructions of one of these sizes,
  whose last instruction and ending pass the test. -/
  | window (sizes : List Nat) (test : Ending → Item → Bool)
  /-- Every maximal run of two or more `SWAPn` and `POP`. -/
  | run

/-- A named rewrite. -/
structure Rule where
  name : String
  shape : Shape
  /-- The replacement of a site, which keeps a continued ending and the
  labels of an exit. -/
  rewrite : Site → Option Site

/-- Whether a site ends its block with a conditional jump. -/
def branches : Ending → Bool
  | .ended (.branch _ _) => true
  | _ => false

/-- Whether a site ends its block with a halt. -/
def halts : Ending → Bool
  | .ended (.halt _) => true
  | _ => false

/-- The site with other instructions. -/
def Site.into (site : Site) (ops : List Item) : Option Site := some { site with ops }

namespace Rule

/-! ## Values -/

/-- `ISZERO ISZERO` before a conditional jump: the jump tests the same. -/
def negatedTwice : Rule where
  name := "ISZERO ISZERO before a branch"
  shape := .window [2] fun e i => branches e && i == .op .iszero
  rewrite site := match site.ops with
    | [.op .iszero, .op .iszero] => if branches site.ending then site.into [] else none
    | _ => none

/-- `DUPk ISZERO DUP1 ISZERO` before a conditional jump becomes `DUPk ISZERO
DUP(k+1)`: the jump tests the copied word itself, which is still on the
stack below its negation. -/
def negatedCopy : Rule where
  name := "DUPk ISZERO DUP1 ISZERO before a branch"
  shape := .window [4] fun e i => branches e && i == .op .iszero
  rewrite site := match site.ops with
    | [.op (.dup k), .op .iszero, .op (.dup d), .op .iszero] =>
      if h : k.val < 15 then
        if branches site.ending && d.val == 0 then
          site.into [.op (.dup k), .op .iszero, .op (.dup ⟨k.val + 1, by omega⟩)]
        else none
      else none
    | _ => none

/-- `ISZERO ISZERO ISZERO` is `ISZERO`. -/
def tripleNegation : Rule where
  name := "ISZERO ISZERO ISZERO"
  shape := .window [3] fun _ i => i == .op .iszero
  rewrite site := match site.ops with
    | [.op .iszero, .op .iszero, .op .iszero] => site.into [.op .iszero]
    | _ => none

/-- `EQ ISZERO` before a conditional jump becomes `SUB`: a difference is not
zero exactly when the words differ. -/
def equalityTest : Rule where
  name := "EQ ISZERO before a branch"
  shape := .window [2] fun e i => branches e && i == .op .iszero
  rewrite site := match site.ops with
    | [.op .eq, .op .iszero] => if branches site.ending then site.into [.op .sub] else none
    | _ => none

/-- `PUSH c EQ ISZERO` before a conditional jump becomes `PUSH c SUB`. -/
def literalTest : Rule where
  name := "PUSH c EQ ISZERO before a branch"
  shape := .window [3] fun e i => branches e && i == .op .iszero
  rewrite site := match site.ops with
    | [p, .op .eq, .op .iszero] =>
      if branches site.ending && p.isPush then site.into [p, .op .sub] else none
    | _ => none

/-- The operations whose two operands commute. -/
def commutative (o : Op) : Bool := [Op.add, .mul, .and, .or, .xor, .eq].contains o

/-- `SWAP1` before an operation whose operands commute. -/
def commuted : Rule where
  name := "SWAP1 before a commutative operation"
  shape := .window [2] fun _ i => i.op?.any commutative
  rewrite site := match site.ops with
    | [.op (.swap n), .op o] => if n.val == 0 && commutative o then site.into [.op o] else none
    | _ => none

/-- The comparison of exchanged operands. -/
def mirror : Op → Option Op
  | .lt => some .gt
  | .gt => some .lt
  | .slt => some .sgt
  | .sgt => some .slt
  | _ => none

/-- `SWAP1` before a comparison becomes the mirrored comparison. -/
def mirrored : Rule where
  name := "SWAP1 before a comparison"
  shape := .window [2] fun _ i => (i.op?.bind mirror).isSome
  rewrite site := match site.ops with
    | [.op (.swap n), .op o] =>
      if n.val == 0 then (mirror o).bind fun m => site.into [.op m] else none
    | _ => none

/-- `PUSH0 PUSH x RETURN` returns no data, as `STOP` does: a zero size reads
no memory at any offset. -/
def emptyReturn : Rule where
  name := "empty RETURN"
  shape := .window [2] fun e i => halts e && i.isPush
  rewrite site := match site.ops, site.ending with
    | [size, offset], .ended (.halt .return) =>
      if size.literal? == some 0 && offset.isPush then
        some { site with ops := [], ending := .ended (.halt .stop) }
      else none
    | _, _ => none

/-- A pure operation on literals becomes the literal of its result, as the
interpreter computes it. -/
def folded : Rule where
  name := "pure operation on literals"
  shape := .window [2, 3, 4] fun _ i => i.op?.any isPure
  rewrite site := do
    let o ← (← site.ops.getLast?).op?
    let operands := site.ops.dropLast
    guard (operands.length == (stackEffect o).1)
    let values ← operands.mapM Item.literal?
    let result ← evaluate o values.reverse
    site.into [.op (Op.pushWord result)]

/-- A literal on top that leaves the operation's operand alone: a zero
added, or-ed or x-or-ed, a zero shift, and a one multiplied by. -/
def neutral : Op → U256 → Bool
  | .add, 0 | .or, 0 | .xor, 0 | .shl, 0 | .shr, 0 | .mul, 1 => true
  | _, _ => false

/-- A literal that the operation ignores. -/
def identity : Rule where
  name := "literal that the operation ignores"
  shape := .window [2] fun _ i => i.op?.any ([Op.add, .or, .xor, .shl, .shr, .mul].contains ·)
  rewrite site := match site.ops with
    | [p, .op o] => p.literal?.bind fun v => if neutral o v then site.into [] else none
    | _ => none

/-- `PUSH 0 MUL` drops its operand: `POP PUSH0` is shorter and cheaper. -/
def absorbed : Rule where
  name := "PUSH 0 MUL"
  shape := .window [2] fun _ i => i == .op .mul
  rewrite site := match site.ops with
    | [p, .op .mul] =>
      if p.literal? == some 0 then site.into [.op .pop, .op (Op.pushWord 0)] else none
    | _ => none

/-- `PUSH 0 EQ` is `ISZERO`. -/
def zeroTest : Rule where
  name := "PUSH 0 EQ"
  shape := .window [2] fun _ i => i == .op .eq
  rewrite site := match site.ops with
    | [p, .op .eq] => if p.literal? == some 0 then site.into [.op .iszero] else none
    | _ => none

/-- `DUPk SWAPk` exchanges the copy with the identical original. -/
def copiedSwap : Rule where
  name := "DUPk SWAPk"
  shape := .window [2] fun _ i => i.op?.any Shuffle.isSwap
  rewrite site := match site.ops with
    | [.op (.dup d), .op (.swap n)] =>
      if d == n then site.into [.op (.dup d)] else none
    | _ => none

/-- The rules on values, in the order they are tried at a site. -/
def values : List Rule :=
  [negatedTwice, negatedCopy, tripleNegation, equalityTest, literalTest, commuted, mirrored,
    emptyReturn, folded, identity, absorbed, zeroTest, copiedSwap]

/-! ## The stack -/

/-- A word pushed and popped at once. -/
def pushPopped : Rule where
  name := "PUSH POP"
  shape := .window [2] fun _ i => i == .op .pop
  rewrite site := match site.ops with
    | [p, .op .pop] => if p.isPush then site.into [] else none
    | _ => none

/-- A copy popped at once. -/
def copyPopped : Rule where
  name := "DUPn POP"
  shape := .window [2] fun _ i => i == .op .pop
  rewrite site := match site.ops with
    | [.op (.dup _), .op .pop] => site.into []
    | _ => none

/-- The same exchange twice. -/
def swapUndone : Rule where
  name := "SWAPn SWAPn"
  shape := .window [2] fun _ i => i.op?.any Shuffle.isSwap
  rewrite site := match site.ops with
    | [.op (.swap a), .op (.swap b)] => if a == b then site.into [] else none
    | _ => none

/-- The operations that take a word and an address, and leave nothing. -/
def stores : List Op := [.mstore, .mstore8, .sstore, .tstore, .log 0]

/-- `DUP1 PUSH c op POP`, where `op` takes two words and leaves none, becomes
`PUSH c op`: the copy that `op` would take is the word that `POP` drops. -/
def storedCopy : Rule where
  name := "DUP1 PUSH op POP"
  shape := .window [4] fun _ i => i == .op .pop
  rewrite site := match site.ops with
    | [.op (.dup d), p, .op s, .op .pop] =>
      if d.val == 0 && p.isPush && stores.contains s then site.into [p, .op s] else none
    | _ => none

/-- `PUSH c MSTORE PUSH c MLOAD` becomes `DUP1 PUSH c MSTORE`: the load reads
back the word just stored, from memory already grown.  It needs one word
more of stack. -/
def reloadedStore : Rule where
  name := "PUSH c MSTORE PUSH c MLOAD"
  shape := .window [4] fun _ i => i == .op .mload
  rewrite site := match site.ops with
    | [a, .op .mstore, b, .op .mload] =>
      if a.isPush && a == b then site.into [.op (.dup 0), a, .op .mstore] else none
    | _ => none

/-- A pure operation whose result is popped becomes the `POP`s of its
operands. -/
def pureDropped : Rule where
  name := "pure operation POP"
  shape := .window [2] fun _ i => i == .op .pop
  rewrite site := match site.ops with
    | [.op o, .op .pop] =>
      if isPure o then site.into (List.replicate (stackEffect o).1 (.op .pop)) else none
    | _ => none

/-- Reindex a push or stack copy when one independent word is added
or removed above its operands. Neither DUP0 nor DUP17 exists. -/
def moved (deeper : Bool) : Item → Option Item
  | .op (.dup n) =>
    let depth := if deeper then n.val + 2 else n.val
    if h : 1 ≤ depth ∧ depth ≤ 16 then some (.op (.dup ⟨depth - 1, by omega⟩)) else none
  | i => if i.isPush then some i else none

/-- Schedule two independent pushes or copies in their final order. -/
def exchanged : Rule where
  name := "independent words SWAP1"
  shape := .window [3] fun _ i => i == .op (.swap 0)
  rewrite site := do
    let [a, b, .op (.swap n)] := site.ops | none
    guard (n.val == 0)
    site.into [← moved false b, ← moved true a]

/-- A run of `SWAPn` and `POP` becomes the run that moves each kept word
once, then pops the dropped ones. -/
def shuffled : Rule where
  name := "SWAP and POP run"
  shape := .run
  rewrite site := do
    let run ← site.ops.mapM Item.op?
    let shorter ← Shuffle.shorten run
    site.into (shorter.map .op)

/-- The words below the start that instructions and then a halt read. -/
def below (ops : List Item) (halt : Op) : Nat := Id.run do
  let mut height : Int := 0
  let mut lowest : Int := 0
  for i in ops do
    let (pops, pushes) := i.effect
    lowest := max lowest (pops - height)
    height := height - pops + pushes
  return (max lowest ((stackEffect halt).1 - height)).toNat

/-- Stack clean-up before a halt: an instruction without effect is dropped
when the rest of the block, the halt included, reads none of the words
below where the rest starts. -/
def haltCleanup : Rule where
  name := "clean-up before a halt"
  shape := .window [1, 2, 3, 4] fun e _ => halts e
  rewrite site := match site.ops, site.ending with
    | c :: rest, .ended (.halt h) =>
      if c.effectFree && below rest h == 0 then site.into rest else none
    | _, _ => none

/-- The rules on the stack, in the order they are tried at a site. -/
def stack : List Rule :=
  [pushPopped, copyPopped, swapUndone, storedCopy, reloadedStore, pureDropped,
    exchanged, shuffled, haltCleanup]

/-! ## Literals -/

/-- The number of zero bits below the lowest set bit of a positive number. -/
def trailingZeros (n : Nat) : Nat := Id.run do
  let mut count := 0
  for i in [0:256] do
    if (n >>> i) % 2 == 1 then break
    count := i + 1
  return count

/-- The forms of a literal at least `2 ^ 32`, the direct push first: its
complement, shifted, its complement shifted, a run of ones, and a high
part shifted then joined to a low part. -/
def forms (v : U256) : List (List Op) :=
  let n := v.toNat
  let push (k : Nat) : Op := Op.pushWord (BitVec.ofNat 256 k)
  let direct := [Op.pushWord v]
  let complement := (~~~v).toNat
  let inverted := [push complement, .not]
  let shifted (k : Nat) (suffix : List Op) : List (List Op) :=
    let shift := trailingZeros k
    if k == 0 || shift == 0 then [] else [[push (k >>> shift), push shift, .shl] ++ suffix]
  let start := trailingZeros n
  let ones := n >>> start
  let width := (ones + 1).log2
  let runs :=
    if n > 0 && ones &&& (ones + 1) == 0 then
      [[push 0, .not] ++ (if width + start < 256 then [push (256 - width), .shr] else [])
        ++ (if start > 0 then [push start, .shl] else [])]
    else []
  let parts := if n < 2 ^ 144 then [] else
    (List.range' 1 4).filterMap fun bytes =>
      let low := n % 2 ^ (8 * bytes)
      let high := n - low
      let shift := trailingZeros high
      let form := [push (high >>> shift), push shift, .shl, push low, .or]
      if low > 0 && high > 0 then some form else none
  direct :: inverted :: shifted n [] ++ shifted complement [.not] ++ runs ++ parts

/-- Choose among all forms under the direct push's byte ceiling.
Use the same objective as the enclosing block, including on revert paths. -/
def cheapest (fork : Evm.Fork) (weight : Weight) (v : U256) : List Op :=
  let direct := [Op.pushWord v]
  let score (ops : List Op) := price fork weight (opsCost fork ops)
  let limit := (score direct).size
  (forms v).foldl (fun best g =>
    let cost := score g
    if cost.size ≤ limit && cost.lt (score best) then g else best) direct

/-- A wide literal pushed in a shorter form, which needs one word more of
stack. -/
def compact (fork : Evm.Fork) : Rule where
  name := "literal in a shorter form"
  shape := .window [1] fun _ i => i.literal?.any (·.toNat ≥ 2 ^ 32)
  rewrite site := match site.ops with
    | [p] => p.literal?.bind fun v =>
      if v.toNat ≥ 2 ^ 32 then
        let form := cheapest fork site.weight v
        if form.length > 1 then site.into (form.map .op) else none
      else none
    | _ => none

/-- The shallowest place to save a word below everything the intervening
operations touch, and the depth at which to recover it. One operand (the
first literal) is already available. Never reach below the words needed
by the first effect. A short stack must fail before the same effects. -/
def shelter (ops : List Item) : Option (Nat × Nat) := do
  let mut depth := 0
  let mut available := 1
  let mut beforeEffect := true
  for op in ops do
    let (take, give) := op.effect
    if take > available then
      guard beforeEffect
      depth := depth + (take - available)
    available := available - take + give
    beforeEffect := beforeEffect && op.effectFree
  return (depth, available)

/-- Lift the word under `depth` others without disturbing their order.
Reversing the swaps buries a word to the same depth. -/
def liftWord (depth : Nat) : Option (List Item) :=
  (List.range depth).mapM fun i =>
    if h : i < 16 then some (.op (.swap ⟨i, h⟩)) else none

/-- Two large literals differing by a small constant can share one push
even when the first value is consumed. Keep the smaller one out of reach
of the intervening code, and add the difference at the appropriate use.
The price and stack-height checks apply to the complete window. -/
def nearby : Rule where
  name := "nearby literals"
  shape := .window (List.range' 3 12) fun _ i => i.literal?.any (·.toNat ≥ 2 ^ 96)
  rewrite site := do
    let first :: tail := site.ops | none
    let a ← first.literal?
    guard (a.toNat ≥ 2 ^ 96)
    let b ← (← tail.getLast?).literal?
    let low := min a.toNat b.toNat
    let delta := max a.toNat b.toNat - low
    guard (delta < 2 ^ 32)
    let middle := tail.dropLast
    let (depth, remaining) ← shelter middle
    if h : depth < 16 then
      let under ← liftWord depth
      let over ← liftWord remaining
      let adjust (v : U256) : List Item :=
        if v.toNat == low then [] else [.op (Op.pushWord (BitVec.ofNat 256 delta)), .op .add]
      site.into ([.op (Op.pushWord (BitVec.ofNat 256 low))] ++ under.reverse ++
        [.op (.dup ⟨depth, h⟩)] ++ adjust a ++ middle ++ over ++ adjust b)
    else none

end Rule
end Omegyu.Compile.Assembly
