import Omegyu.Ir.Free

/-!
# Fused checks

A check is a branch with an arm that reverts with no data.  Its failure
word is not zero exactly when it reverts: the condition, or its negation
when the other arm reverts.  A check whose code after it is bindings and
then another check becomes the bindings, then one check on the disjunction
of the two failure words, when no binding names a variable the first
failure word reads.  A path that failed the first check now computes the
bindings, which change nothing, and reverts with no data at the second
check's place.  Checks fuse from the last of a run up, so a run of checks
becomes one.

Each fusion saves a conditional jump to the revert, for an `OR`.  A check
joins the next whatever words its failure word reads.  Requiring them to be
read at the next check or after, so that no word lives longer, saved no
byte and cost gas on the examples: the emitter pops no word that dies, and
a word kept alive costs at most a `DUP`.

`Omegyu/Ir/Law/Checks.lean` proves that fused code does what the code did.
-/

namespace Omegyu.Ir

/-- A word that is not zero exactly when a word is zero. -/
def Expr.negation : Expr → Expr
  | .un .iszero w => w
  | w => .un .iszero w

namespace Expr

/-- Pull a common projection outside a union. The same mask or shift
then needs one instruction and one operand for the whole group. -/
def factor? : Expr → Expr → Option Expr
  | bin .shr k a, bin .shr j b => if k == j then some (bin .shr k (bin .or a b)) else none
  | bin .shl k a, bin .shl j b => if k == j then some (bin .shl k (bin .or a b)) else none
  | bin .and a k, bin .and b j =>
    if k == j then some (bin .and (bin .or a b) k)
    else if a == b then some (bin .and a (bin .or k j))
    else none
  | _, _ => none

/-- Checks fuse from right to left. Combine adjacent projections even
when another failure word follows them. Inspect only the next pair. -/
def either (a b : Expr) : Expr :=
  match factor? a b with
  | some e => e
  | none =>
    match b with
    | bin .or x y =>
      match factor? a x with
      | some e => bin .or e y
      | none => bin .or a b
    | _ => bin .or a b

/-- A branch accepts any nonzero word. Disagreement can use XOR, and
a double zero test can pass the original word to the branch. -/
def inverted : Expr → Expr
  | bin .eq a b => bin .xor a b
  | e => e.negation

/-- Keep literal equality visible to outlining and path reasoning until
the last pass. In particular, selector tests can share their code. -/
def equality (a b : Expr) : Expr :=
  if a = lit 0 then un .iszero b
  else if b = lit 0 then un .iszero a
  else bin .eq a b

/-- Propagate a demand for zero through OR and ISZERO. Stop at every
operation that can observe individual bits, including AND. -/
def test : Expr → Expr
  | un .iszero e => e.test.inverted
  | bin .or a b => either a.test b.test
  | bin .eq a b => equality a b
  | bin .lt (lit n) x => if n = 0 then x else bin .lt (lit n) x
  | bin .gt x (lit n) => if n = 0 then x else bin .gt x (lit n)
  | e => e

end Expr

namespace Code

/-- Whether code reverts with no data. -/
def quiet : Code → Bool
  | revert _ (.lit w) => w == 0
  | _ => false

/-- The failure word of a branch that is a check, and the code after it. -/
def check (condition : Expr) (nonzero zero : Code) : Option (Expr × Code) :=
  if nonzero.quiet then some (condition, zero)
  else if zero.quiet then some (condition.inverted, nonzero)
  else none

/-- Code after bindings, the first outermost. -/
def lets (bindings : List (Var × Expr)) (rest : Code) : Code :=
  bindings.foldr (fun (v, e) rest => let_ v e rest) rest

/-- The bindings that code starts with, then the failure word of the check
after them and the code after that check, when there is one. -/
def leading : Code → Option (List (Var × Expr) × Expr × Code)
  | let_ v e rest => (leading rest).map fun (bindings, failure, after) =>
    ((v, e) :: bindings, failure, after)
  | branch condition nonzero zero =>
    (check condition nonzero zero).map fun (failure, after) => ([], failure, after)
  | _ => none

/-- A check of a failure word before code, which is `alone`, joined with
the check that the code leads with when no binding before that one names a
variable the failure word reads. -/
def joined (failure : Expr) (after alone : Code) : Code :=
  match leading after with
  | some (bindings, next, rest) =>
    if bindings.all fun (v, _) => !failure.free.contains v then
      lets bindings (branch (Expr.either failure next) (revert (.lit 0) (.lit 0)) rest)
    else alone
  | none => alone

/-- The code with its runs of checks fused, from the last of each up. -/
def fuse : Code → Code
  | let_ v e rest => let_ v e rest.fuse
  | sload v region key rest => sload v region key rest.fuse
  | sstore region key value rest => sstore region key value rest.fuse
  | mload v offset rest => mload v offset rest.fuse
  | mstore offset value rest => mstore offset value rest.fuse
  | mstore8 offset value rest => mstore8 offset value rest.fuse
  | mcopy target source size rest => mcopy target source size rest.fuse
  | calldatacopy target source size rest => calldatacopy target source size rest.fuse
  | codecopy target source size rest => codecopy target source size rest.fuse
  | returndatacopy target source size rest => returndatacopy target source size rest.fuse
  | returndatasize v rest => returndatasize v rest.fuse
  | alloc v size rest => alloc v size rest.fuse
  | keccak v offset size rest => keccak v offset size rest.fuse
  | log topics offset size rest => log topics offset size rest.fuse
  | call ok kind target value offset size out outSize rest =>
    call ok kind target value offset size out outSize rest.fuse
  | create v value offset size salt rest => create v value offset size salt rest.fuse
  | extcodesize v account rest => extcodesize v account rest.fuse
  | balance v account rest => balance v account rest.fuse
  | branch condition nonzero zero =>
    let condition := condition.test
    match check condition nonzero.fuse zero.fuse with
    | some (failure, after) => joined failure after (branch condition nonzero.fuse zero.fuse)
    | none => branch condition nonzero.fuse zero.fuse
  | join j params body scope => join j params body.fuse scope.fuse
  | loop count index state init body after => loop count index state init body.fuse after.fuse
  | proc p params body scope => proc p params body.fuse scope.fuse
  | invoke p args results rest => invoke p args results rest.fuse
  | code => code

end Code
end Omegyu.Ir
