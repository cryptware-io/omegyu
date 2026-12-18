import Omegyu.Ir.Syntax

/-!
# Free variables

The variables code reads from its scope.  Code means the same in two
scopes that agree on them (`Omegyu/Ir/Law/Free.lean`), which is what lets
a pass drop a binding nothing reads.  A procedure's body reads none: it
runs with its parameters alone.
-/

namespace Omegyu.Ir

namespace Expr

/-- The variables an expression reads. -/
def free : Expr → List Var
  | lit _ | env _ => []
  | var v => [v]
  | input _ x | un _ x => x.free
  | bin _ x y => x.free ++ y.free
  | tern _ x y z => x.free ++ y.free ++ z.free

end Expr

/-- The variables some expressions read. -/
def frees (es : List Expr) : List Var := es.flatMap Expr.free

/-- The variables of a list that are not among some bound ones. -/
def unbound (bound : List Var) (vs : List Var) : List Var := vs.filter (!bound.contains ·)

namespace Code

/-- The variables code reads from its scope. -/
def free : Code → List Var
  | let_ v e rest => e.free ++ unbound [v] rest.free
  | sload v _ key rest => key.free ++ unbound [v] rest.free
  | sstore _ key value rest => key.free ++ value.free ++ rest.free
  | mload v offset rest => offset.free ++ unbound [v] rest.free
  | mstore offset value rest | mstore8 offset value rest =>
    offset.free ++ value.free ++ rest.free
  | mcopy target source size rest | calldatacopy target source size rest
  | codecopy target source size rest | returndatacopy target source size rest =>
    target.free ++ source.free ++ size.free ++ rest.free
  | returndatasize v rest => unbound [v] rest.free
  | alloc v size rest => size.free ++ unbound [v] rest.free
  | keccak v offset size rest => offset.free ++ size.free ++ unbound [v] rest.free
  | log topics offset size rest => frees topics ++ offset.free ++ size.free ++ rest.free
  | call ok _ target value offset size out outSize rest =>
    target.free ++ value.free ++ offset.free ++ size.free ++ out.free ++ outSize.free ++
      unbound [ok] rest.free
  | create v value offset size salt rest =>
    value.free ++ offset.free ++ size.free ++ frees salt.toList ++ unbound [v] rest.free
  | extcodesize v account rest | balance v account rest =>
    account.free ++ unbound [v] rest.free
  | branch condition nonzero zero => condition.free ++ nonzero.free ++ zero.free
  | join _ params body scope => unbound params body.free ++ scope.free
  | jump _ args => frees args
  | loop count index state init body after =>
    count.free ++ frees init ++ unbound (index :: state) body.free ++ unbound state after.free
  | continue_ state => frees state
  -- A procedure's body reads none of the variables around it.
  | proc _ _ _ scope => scope.free
  | invoke _ args results rest => frees args ++ unbound results rest.free
  | yield results => frees results
  | ret offset size | revert offset size | limit _ offset size => offset.free ++ size.free
  | stop | panic _ | bubble | deploy => []

end Code
end Omegyu.Ir
