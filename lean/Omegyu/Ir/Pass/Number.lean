import Omegyu.Ir.Free
import Omegyu.Ir.Pass.Fold

/-!
# Numbering

Knows, along each path, what the code before it established, as equations
between expressions: a binding says that its variable holds its
expression, and a branch taken says that its condition is zero or not, and
what that tells of the comparison, conjunction or difference it is.  The
equations also bound words: a comparison with a constant or a shift known
to be zero bounds its operand, and a binding bounds its variable by the
form of its expression.

Each expression is rewritten from its leaves up: every node is folded; a
comparison with a constant, a shift or a mask that the bounds decide is
its value; and a node an equation gives an atom for, a constant, a
variable or a fact of the call, becomes the atom.  So a variable bound to
a constant or to a copy reads it, an expression already bound reads the
variable bound to it, and a condition the path decides is its value.  A
branch the path decides is the arm taken.  Equations match up to the order
of operands: `gt x y` is `lt y x`, and commutative instructions have their
operands in one order.

An equation that reads a variable is forgotten where the variable is bound
again, so code that shadows a name is numbered correctly too.  A
procedure's body, which reads no variable around it, starts knowing
nothing; an invocation forgets what read its results.

`Omegyu/Ir/Law/Number.lean` proves that numbered code does what the code
did.
-/

namespace Omegyu.Ir

/-- Two expressions of one value. -/
abbrev Fact := Expr × Expr

/-- The equations known on a path, the latest first. -/
abbrev Facts := List Fact

/-- Whether the operands of an instruction can be exchanged. -/
def Op2.commutes : Op2 → Bool
  | .add | .mul | .and | .or | .xor | .eq => true
  | _ => false

namespace Expr

/-- Whether an expression is a constant, a variable or a fact of the call. -/
def atom : Expr → Bool
  | lit _ | var _ | env _ => true
  | _ => false

/-- What reading an expression costs, in the order an equation prefers to
read an atom: a constant, a fact of the call, a variable, anything else. -/
def cost : Expr → Nat
  | lit _ => 0
  | env _ => 1
  | var _ => 2
  | _ => 3

/-- The order of the operands of a commutative instruction in a key. -/
def before : Expr → Expr → Bool
  | lit a, lit b => a.toNat < b.toNat
  | var a, var b => a < b
  | x, y => x.cost < y.cost

/-- The expression in the form equations are matched in: `gt x y` as
`lt y x`, and a commutative instruction with its operands in order. -/
def key : Expr → Expr
  | bin .gt x y => bin .lt y x
  | bin op x y => if op.commutes && before y x then bin op y x else bin op x y
  | e => e

end Expr

namespace Facts

/-- The atom an equation gives for an expression, else the expression. -/
def find (K : Facts) (e : Expr) : Expr :=
  let k := e.key
  match K.find? (·.1 == k) with
  | some f => f.2
  | none => e

/-- The equations that read none of some variables. -/
def forget (vs : List Var) (K : Facts) : Facts :=
  K.filter fun f => !vs.any fun v => f.1.free.contains v || f.2.free.contains v

end Facts

/-- The greatest word, as a number. -/
def greatest : Nat := 2 ^ 256 - 1

/-- An upper bound on a bitwise OR bounds each operand, recursively. -/
def Expr.includes (e : Expr) : Expr → Bool
  | t@(.bin .or x y) => t == e || includes e x || includes e y
  | t => t == e

/-- The number an equation bounds an expression by: `x` is at most `k`
where `lt k x` is 0, below `k` where `lt x k` is 1, below `2^s` where
`shr s x` is 0. -/
def Fact.bound (e : Expr) : Fact → Nat
  | (.bin .lt (.lit k) x, .lit w) => if e.includes x && w == 0 then k.toNat else greatest
  | (.bin .lt x (.lit k), .lit w) => if e.includes x && w == 1 then k.toNat - 1 else greatest
  | (.bin .shr (.lit s) x, .lit w) =>
    if e.includes x && w == 0 && s.toNat < 256 then 2 ^ s.toNat - 1 else greatest
  | _ => greatest

/-- The number a fact of the call is at most: an address has 160 bits. -/
def Env.most : Env → Nat
  | .address | .caller | .origin => 2 ^ 160 - 1
  | _ => greatest

/-- The number an instruction's value is at most, from numbers its operands
are at most. -/
def Op2.most : Op2 → Nat → Nat → Nat
  | .add, a, b | .or, a, b => min greatest (a + b)
  | .shl, a, b => if a < 256 then min greatest (b <<< a) else greatest
  | .mul, a, b => min greatest (a * b)
  | .div, a, _ | .shr, _, a => a
  | .mod, a, b => min a (b - 1)
  | .lt, _, _ | .gt, _, _ | .eq, _, _ => 1
  | .and, a, b => min a b
  | .byte, _, _ => 255
  | _, _, _ => greatest

namespace Facts

/-- The least number the equations bound an expression by. -/
def bound (K : Facts) (e : Expr) : Nat := K.foldr (fun f b => min (f.bound e) b) greatest

/-- A number the value of an expression is at most, by its form and the
equations. -/
def most (K : Facts) : Expr → Nat
  | .lit w => w.toNat
  | e@(.var _) | e@(.input _ _) => K.bound e
  | e@(.env x) => min (K.bound e) x.most
  | e@(.un op _) => min (K.bound e) (if op == .iszero then 1 else greatest)
  | e@(.bin .shr (.lit s) x) => min (K.bound e) (K.most x >>> s.toNat)
  | e@(.bin op x y) => min (K.bound e) (op.most (K.most x) (K.most y))
  | e@(.tern _ _ _ n) => min (K.bound e) (K.most n - 1)

/-- A mask may clear bits in the middle of a word and still preserve
the entire range of possible low bits. -/
def keeps (upper mask : Nat) : Bool :=
  let low := 2 ^ (upper.log2 + 1) - 1
  upper ≤ mask && (low &&& mask) == low

/-- The expression with its root decided by the bounds of its operands
when it can be: a comparison with a constant, a shift of a word below the
power, a mask of a word that fits in it. -/
def ranged (K : Facts) : Expr → Expr
  | e@(.bin .lt x (.lit k)) | e@(.bin .gt (.lit k) x) =>
    if K.most x < k.toNat then .lit 1 else e
  | e@(.bin .lt (.lit k) x) | e@(.bin .gt x (.lit k)) =>
    if K.most x ≤ k.toNat then .lit 0 else e
  | e@(.bin .shr (.lit s) x) =>
    if 256 ≤ s.toNat || K.most x < 2 ^ s.toNat then .lit 0 else e
  | e@(.bin .and x (.lit m)) | e@(.bin .and (.lit m) x) =>
    if keeps (K.most x) m.toNat then x else e
  | e => e

/-- The equations after a variable is bound to an expression: those that
read the variable forgotten, and the binding added unless its expression
reads the variable.  An atom is what the variable reads; any other
expression reads the variable, which is at most what the expression is. -/
def set (K : Facts) (v : Var) (e : Expr) : Facts :=
  let most := K.most e
  let K := K.forget [v]
  let k := e.key
  if e.atom then if k.free.contains v then K else (.var v, k) :: K
  else
    let K :=
      if most < greatest then (.bin .lt (.lit (BitVec.ofNat 256 most)) (.var v), .lit 0) :: K
      else K
    if k.free.contains v then K else (k, .var v) :: K

end Facts

namespace Expr

/-- The expression with what equations know used: from its leaves up, each
node folded, decided by bounds and read as the atom an equation gives for
it. -/
def known (K : Facts) : Expr → Expr
  | lit w => lit w
  | var v => K.find (var v)
  | env e => K.find (env e)
  | input op x => K.find (input op (x.known K))
  | un op x => K.find (step1 op (x.known K))
  | bin op x y => K.find (K.ranged (step2 op (x.known K) (y.known K)))
  | tern op x y z => K.find (step3 op (x.known K) (y.known K) (z.known K))

/-- The equation of two expressions of one value: the costlier read as the
cheaper, when that is an atom. -/
def equal (a b : Expr) : Facts :=
  if b.atom && b.cost ≤ a.cost then [(a.key, b)]
  else if a.atom then [(b.key, a)]
  else []

/-- The equation a condition gives where it is not zero (`true`), as 1 for
a comparison, or zero (`false`). -/
def said (c : Expr) : Bool → Fact
  | true => if c.flag then (c.key, lit 1) else (un .iszero c, lit 0)
  | false => (c.key, lit 0)

/-- The equations that hold where a condition is not zero (`true`) or zero
(`false`): the condition's own, and what it tells of its operands. -/
def told : Expr → Bool → Facts
  | un .iszero x, holds => x.told !holds
  | c@(bin .and x y), true => c.said true :: x.told true ++ y.told true
  | c@(bin .or x y), false => c.said false :: x.told false ++ y.told false
  | c@(bin .lt x y), true => [c.said true, (bin .lt y x, lit 0), ((bin .eq x y).key, lit 0)]
  | c@(bin .gt x y), true => [c.said true, (bin .lt x y, lit 0), ((bin .eq x y).key, lit 0)]
  | c@(bin .eq x y), true => c.said true :: equal x y
  | c@(bin .sub x y), false | c@(bin .xor x y), false => c.said false :: equal x y
  | c, holds => [c.said holds]

end Expr

/-- Whether the equations decide that a condition is not zero. -/
def Facts.decides (K : Facts) (c : Expr) : Option Bool :=
  match K.find (Expr.step1 .iszero c) with
  | .lit w => some (w == 0)
  | _ => none

/-- The loop counter is strictly below the trip count on every turn.
Only add this equation if binding the index and state leaves both
operands with their intended meanings. -/
def Facts.inLoop (K : Facts) (count : Expr) (index : Var) (state : List Var) : Facts :=
  let bound := count.known K
  let boundVars := index :: state
  let fixed := K.forget boundVars
  if index ∈ state ∨ ∃ v ∈ bound.free, v ∈ boundVars then fixed
  else (Expr.bin .lt (.var index) bound).told true ++ fixed

namespace Code

/-- The code with what equations that hold where it starts know used, and
what each step and branch tells learnt on the way. -/
def numberUnder (K : Facts) : Code → Code
  | let_ v e rest =>
    let e := e.known K
    let_ v e (rest.numberUnder (K.set v e))
  | sload v region key rest => sload v region (key.known K) (rest.numberUnder (K.forget [v]))
  | sstore region key value rest =>
    sstore region (key.known K) (value.known K) (rest.numberUnder K)
  | mload v offset rest => mload v (offset.known K) (rest.numberUnder (K.forget [v]))
  | mstore offset value rest => mstore (offset.known K) (value.known K) (rest.numberUnder K)
  | mstore8 offset value rest => mstore8 (offset.known K) (value.known K) (rest.numberUnder K)
  | mcopy target source size rest =>
    mcopy (target.known K) (source.known K) (size.known K) (rest.numberUnder K)
  | calldatacopy target source size rest =>
    calldatacopy (target.known K) (source.known K) (size.known K) (rest.numberUnder K)
  | codecopy target source size rest =>
    codecopy (target.known K) (source.known K) (size.known K) (rest.numberUnder K)
  | returndatacopy target source size rest =>
    returndatacopy (target.known K) (source.known K) (size.known K) (rest.numberUnder K)
  | returndatasize v rest => returndatasize v (rest.numberUnder (K.forget [v]))
  | alloc v size rest => alloc v (size.known K) (rest.numberUnder (K.forget [v]))
  | keccak v offset size rest =>
    keccak v (offset.known K) (size.known K) (rest.numberUnder (K.forget [v]))
  | log topics offset size rest =>
    log (topics.map (·.known K)) (offset.known K) (size.known K) (rest.numberUnder K)
  | call ok kind target value offset size out outSize rest =>
    call ok kind (target.known K) (value.known K) (offset.known K) (size.known K)
      (out.known K) (outSize.known K) (rest.numberUnder (K.forget [ok]))
  | create v value offset size salt rest =>
    create v (value.known K) (offset.known K) (size.known K) (salt.map (·.known K))
      (rest.numberUnder (K.forget [v]))
  | extcodesize v account rest =>
    extcodesize v (account.known K) (rest.numberUnder (K.forget [v]))
  | balance v account rest => balance v (account.known K) (rest.numberUnder (K.forget [v]))
  | branch condition nonzero zero =>
    let condition := condition.known K
    match K.decides condition with
    | some true => nonzero.numberUnder K
    | some false => zero.numberUnder K
    | none =>
      branch condition (nonzero.numberUnder (condition.told true ++ K))
        (zero.numberUnder (condition.told false ++ K))
  | join j params body scope =>
    join j params (body.numberUnder (K.forget params)) (scope.numberUnder K)
  | jump j args => jump j (args.map (·.known K))
  | loop count index state init body after =>
    loop (count.known K) index state (init.map (·.known K))
      (body.numberUnder (K.inLoop count index state)) (after.numberUnder (K.forget state))
  | continue_ state => continue_ (state.map (·.known K))
  | proc p params body scope => proc p params (body.numberUnder []) (scope.numberUnder K)
  | invoke p args results rest =>
    invoke p (args.map (·.known K)) results (rest.numberUnder (K.forget results))
  | yield results => yield (results.map (·.known K))
  | stop => stop
  | ret offset size => ret (offset.known K) (size.known K)
  | revert offset size => revert (offset.known K) (size.known K)
  | limit b p n => limit b (p.known K) (n.known K)
  | panic code => panic code
  | bubble => bubble
  | deploy => deploy

/-- The code with values the path already has reused and branches the path
decides removed. -/
def number (code : Code) : Code := code.numberUnder []

end Code
end Omegyu.Ir
