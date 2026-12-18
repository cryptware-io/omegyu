import Omegyu.Ir.Semantics

/-!
# Folding

Computes what is known when the contract is compiled: an instruction on
constants is its value, an instruction with a neutral or absorbing
constant is its other operand or the constant, an instruction on the same
expression twice is what it always gives, a product, quotient or remainder
by a power of two is a shift or a mask, and a branch on a constant is the
branch taken.

`Omegyu/Ir/Law/Fold.lean` proves that folded code does what the code did.
-/

namespace Omegyu.Ir

/-- The exponent of a word that is a power of two. -/
def log2? (w : U256) : Option Nat :=
  let k := Nat.log2 w.toNat
  if w.toNat = 2 ^ k then some k else none

namespace Expr

/-- Whether an expression is a comparison, whose value is 0 or 1. -/
def flag : Expr → Bool
  | un .iszero _ | bin .lt _ _ | bin .gt _ _ | bin .slt _ _ | bin .sgt _ _
  | bin .eq _ _ => true
  | _ => false

/-- An instruction of one operand, simplified at its root. -/
def step1 : Op1 → Expr → Expr
  | op, lit x => lit (op.eval x)
  | .iszero, un .iszero x => if x.flag then x else un .iszero (un .iszero x)
  | .not, un .not x => x
  | .iszero, bin .sub x y | .iszero, bin .xor x y => bin .eq x y
  | op, x => un op x

/-- An instruction of two operands, simplified at its root. -/
def step2 (op : Op2) (x y : Expr) : Expr :=
  match op, x, y with
  | op, lit a, lit b => lit (op.eval a b)
  | .add, bin .add x (lit a), lit b => bin .add x (lit (a + b))
  | .and, un .iszero x, un .iszero y => un .iszero (bin .or x y)
  | .and, bin .lt x (lit a), bin .lt y (lit b) =>
    if a = b then
      if x = y then bin .lt x (lit a)
      else match log2? a with
        | some _ => bin .lt (bin .or x y) (lit a)
        | none => bin .and (bin .lt x (lit a)) (bin .lt y (lit b))
    else bin .and (bin .lt x (lit a)) (bin .lt y (lit b))
  | .and, bin .and x (lit a), lit b => bin .and x (lit (a &&& b))
  | .or, bin .or x (lit a), lit b => bin .or x (lit (a ||| b))
  | .xor, bin .xor x (lit a), lit b => bin .xor x (lit (a ^^^ b))
  | .add, x, lit b => if b = 0 then x else bin .add x (lit b)
  | .add, lit a, y => if a = 0 then y else bin .add (lit a) y
  | .sub, x, lit b => if b = 0 then x else bin .sub x (lit b)
  | .mul, x, lit b =>
    if b = 0 then lit 0 else if b = 1 then x
    else match log2? b with
      | some k => bin .shl (lit (BitVec.ofNat 256 k)) x
      | none => bin .mul x (lit b)
  | .mul, lit a, y =>
    if a = 0 then lit 0 else if a = 1 then y
    else match log2? a with
      | some k => bin .shl (lit (BitVec.ofNat 256 k)) y
      | none => bin .mul (lit a) y
  | .div, x, lit b =>
    if b = 0 then lit 0 else if b = 1 then x
    else match log2? b with
      | some k => bin .shr (lit (BitVec.ofNat 256 k)) x
      | none => bin .div x (lit b)
  | .mod, x, lit b =>
    if b = 0 then lit 0 else if b = 1 then lit 0
    else match log2? b with
      | some _ => bin .and x (lit (b - 1))
      | none => bin .mod x (lit b)
  | .and, x, lit b => if b = 0 then lit 0 else if b = ~~~0 then x else bin .and x (lit b)
  | .and, lit a, y => if a = 0 then lit 0 else if a = ~~~0 then y else bin .and (lit a) y
  | .or, x, lit b => if b = 0 then x else if b = ~~~0 then lit b else bin .or x (lit b)
  | .or, lit a, y => if a = 0 then y else if a = ~~~0 then lit a else bin .or (lit a) y
  | .xor, x, lit b => if b = 0 then x else if b = ~~~0 then un .not x else bin .xor x (lit b)
  | .xor, lit a, y => if a = 0 then y else if a = ~~~0 then un .not y else bin .xor (lit a) y
  | .lt, x, lit b => if b = 0 then lit 0 else if b = 1 then un .iszero x else bin .lt x (lit b)
  | .gt, lit a, y => if a = 0 then lit 0 else if a = 1 then un .iszero y else bin .gt (lit a) y
  | .shl, lit a, y => if a = 0 then y else bin .shl (lit a) y
  | .shr, lit a, y => if a = 0 then y else bin .shr (lit a) y
  | op, x, y =>
    if x = y then
      match op with
      | .sub | .xor | .lt | .gt => lit 0
      | .eq => lit 1
      | .and | .or => x
      | op => bin op x y
    else bin op x y

/-- An instruction of three operands, simplified at its root. -/
def step3 : Op3 → Expr → Expr → Expr → Expr
  | op, lit x, lit y, lit z => lit (op.eval x y z)
  | op, x, y, z => tern op x y z

/-- The expression with what is known computed, from its leaves up. -/
def fold : Expr → Expr
  | lit w => lit w
  | var v => var v
  | env e => env e
  | input op offset => input op offset.fold
  | un op x => step1 op x.fold
  | bin op x y => step2 op x.fold y.fold
  | tern op x y z => step3 op x.fold y.fold z.fold

end Expr

namespace Code

/-- The code with a function applied to each of its expressions. -/
def mapExprs (f : Expr → Expr) : Code → Code
  | let_ v e rest => let_ v (f e) (rest.mapExprs f)
  | sload v region key rest => sload v region (f key) (rest.mapExprs f)
  | sstore region key value rest => sstore region (f key) (f value) (rest.mapExprs f)
  | mload v offset rest => mload v (f offset) (rest.mapExprs f)
  | mstore offset value rest => mstore (f offset) (f value) (rest.mapExprs f)
  | mstore8 offset value rest => mstore8 (f offset) (f value) (rest.mapExprs f)
  | mcopy target source size rest => mcopy (f target) (f source) (f size) (rest.mapExprs f)
  | calldatacopy target source size rest =>
    calldatacopy (f target) (f source) (f size) (rest.mapExprs f)
  | codecopy target source size rest => codecopy (f target) (f source) (f size) (rest.mapExprs f)
  | returndatacopy target source size rest =>
    returndatacopy (f target) (f source) (f size) (rest.mapExprs f)
  | returndatasize v rest => returndatasize v (rest.mapExprs f)
  | alloc v size rest => alloc v (f size) (rest.mapExprs f)
  | keccak v offset size rest => keccak v (f offset) (f size) (rest.mapExprs f)
  | log topics offset size rest => log (topics.map f) (f offset) (f size) (rest.mapExprs f)
  | call ok kind target value offset size out outSize rest =>
    call ok kind (f target) (f value) (f offset) (f size) (f out) (f outSize)
      (rest.mapExprs f)
  | create v value offset size salt rest =>
    create v (f value) (f offset) (f size) (salt.map f) (rest.mapExprs f)
  | extcodesize v account rest => extcodesize v (f account) (rest.mapExprs f)
  | balance v account rest => balance v (f account) (rest.mapExprs f)
  | branch condition nonzero zero => branch (f condition) (nonzero.mapExprs f) (zero.mapExprs f)
  | join j params body scope => join j params (body.mapExprs f) (scope.mapExprs f)
  | jump j args => jump j (args.map f)
  | loop count index state init body after =>
    loop (f count) index state (init.map f) (body.mapExprs f) (after.mapExprs f)
  | continue_ state => continue_ (state.map f)
  | proc p params body scope => proc p params (body.mapExprs f) (scope.mapExprs f)
  | invoke p args results rest => invoke p (args.map f) results (rest.mapExprs f)
  | yield results => yield (results.map f)
  | stop => stop
  | ret offset size => ret (f offset) (f size)
  | revert offset size => revert (f offset) (f size)
  | limit b p n => limit b (f p) (f n)
  | panic code => panic code
  | bubble => bubble
  | deploy => deploy

/-- The code without the branches a constant condition never takes. -/
def prune : Code → Code
  | let_ v e rest => let_ v e rest.prune
  | sload v region key rest => sload v region key rest.prune
  | sstore region key value rest => sstore region key value rest.prune
  | mload v offset rest => mload v offset rest.prune
  | mstore offset value rest => mstore offset value rest.prune
  | mstore8 offset value rest => mstore8 offset value rest.prune
  | mcopy target source size rest => mcopy target source size rest.prune
  | calldatacopy target source size rest => calldatacopy target source size rest.prune
  | codecopy target source size rest => codecopy target source size rest.prune
  | returndatacopy target source size rest => returndatacopy target source size rest.prune
  | returndatasize v rest => returndatasize v rest.prune
  | alloc v size rest => alloc v size rest.prune
  | keccak v offset size rest => keccak v offset size rest.prune
  | log topics offset size rest => log topics offset size rest.prune
  | call ok kind target value offset size out outSize rest =>
    call ok kind target value offset size out outSize rest.prune
  | create v value offset size salt rest => create v value offset size salt rest.prune
  | extcodesize v account rest => extcodesize v account rest.prune
  | balance v account rest => balance v account rest.prune
  | branch condition nonzero zero =>
    match condition with
    | .lit w => if w ≠ 0 then nonzero.prune else zero.prune
    | condition => branch condition nonzero.prune zero.prune
  | join j params body scope => join j params body.prune scope.prune
  | loop count index state init body after => loop count index state init body.prune after.prune
  | proc p params body scope => proc p params body.prune scope.prune
  | invoke p args results rest => invoke p args results rest.prune
  | code => code

/-- The code with what is known computed and the branches never taken
removed. -/
def fold (code : Code) : Code := (code.mapExprs Expr.fold).prune

end Code
end Omegyu.Ir
