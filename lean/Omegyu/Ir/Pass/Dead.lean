import Omegyu.Ir.Free

/-!
# Dead bindings

Removes a binding nothing reads when computing it changes nothing: a pure
expression, or a read of storage, memory, the size of returned data, a
hash, another account's code size or balance.  An allocation, a call and
an invocation stay, read or not.

`Omegyu/Ir/Law/Dead.lean` proves that swept code does what the code did.
-/

namespace Omegyu.Ir.Code

/-- The code without the bindings nothing reads, and the variables it
reads from its scope: the free variables of the result, computed with it
so that the code is traversed once. -/
def sweep : Code → Code × List Var
  | let_ v e rest =>
    let (rest, fv) := rest.sweep
    if fv.contains v then (let_ v e rest, e.free ++ unbound [v] fv) else (rest, fv)
  | sload v region key rest =>
    let (rest, fv) := rest.sweep
    if fv.contains v then (sload v region key rest, key.free ++ unbound [v] fv) else (rest, fv)
  | sstore region key value rest =>
    let (rest, fv) := rest.sweep
    (sstore region key value rest, key.free ++ value.free ++ fv)
  | mload v offset rest =>
    let (rest, fv) := rest.sweep
    if fv.contains v then (mload v offset rest, offset.free ++ unbound [v] fv) else (rest, fv)
  | mstore offset value rest =>
    let (rest, fv) := rest.sweep
    (mstore offset value rest, offset.free ++ value.free ++ fv)
  | mstore8 offset value rest =>
    let (rest, fv) := rest.sweep
    (mstore8 offset value rest, offset.free ++ value.free ++ fv)
  | mcopy target source size rest =>
    let (rest, fv) := rest.sweep
    (mcopy target source size rest, target.free ++ source.free ++ size.free ++ fv)
  | calldatacopy target source size rest =>
    let (rest, fv) := rest.sweep
    (calldatacopy target source size rest, target.free ++ source.free ++ size.free ++ fv)
  | codecopy target source size rest =>
    let (rest, fv) := rest.sweep
    (codecopy target source size rest, target.free ++ source.free ++ size.free ++ fv)
  | returndatacopy target source size rest =>
    let (rest, fv) := rest.sweep
    (returndatacopy target source size rest, target.free ++ source.free ++ size.free ++ fv)
  | returndatasize v rest =>
    let (rest, fv) := rest.sweep
    if fv.contains v then (returndatasize v rest, unbound [v] fv) else (rest, fv)
  | alloc v size rest =>
    let (rest, fv) := rest.sweep
    (alloc v size rest, size.free ++ unbound [v] fv)
  | keccak v offset size rest =>
    let (rest, fv) := rest.sweep
    if fv.contains v then (keccak v offset size rest, offset.free ++ size.free ++ unbound [v] fv)
    else (rest, fv)
  | log topics offset size rest =>
    let (rest, fv) := rest.sweep
    (log topics offset size rest, frees topics ++ offset.free ++ size.free ++ fv)
  | call ok kind target value offset size out outSize rest =>
    let (rest, fv) := rest.sweep
    (call ok kind target value offset size out outSize rest,
      target.free ++ value.free ++ offset.free ++ size.free ++ out.free ++ outSize.free ++
        unbound [ok] fv)
  | create v value offset size salt rest =>
    let (rest, fv) := rest.sweep
    (create v value offset size salt rest,
      value.free ++ offset.free ++ size.free ++ frees salt.toList ++ unbound [v] fv)
  | extcodesize v account rest =>
    let (rest, fv) := rest.sweep
    if fv.contains v then (extcodesize v account rest, account.free ++ unbound [v] fv)
    else (rest, fv)
  | balance v account rest =>
    let (rest, fv) := rest.sweep
    if fv.contains v then (balance v account rest, account.free ++ unbound [v] fv) else (rest, fv)
  | branch condition nonzero zero =>
    let (nonzero, fn) := nonzero.sweep
    let (zero, fz) := zero.sweep
    (branch condition nonzero zero, condition.free ++ fn ++ fz)
  | join j params body scope =>
    let (body, fb) := body.sweep
    let (scope, fs) := scope.sweep
    (join j params body scope, unbound params fb ++ fs)
  | jump j args => (jump j args, frees args)
  | loop count index state init body after =>
    let (body, fb) := body.sweep
    let (after, fa) := after.sweep
    (loop count index state init body after,
      count.free ++ frees init ++ unbound (index :: state) fb ++ unbound state fa)
  | continue_ state => (continue_ state, frees state)
  | proc p params body scope =>
    let (body, _) := body.sweep
    let (scope, fs) := scope.sweep
    (proc p params body scope, fs)
  | invoke p args results rest =>
    let (rest, fv) := rest.sweep
    (invoke p args results rest, frees args ++ unbound results fv)
  | yield results => (yield results, frees results)
  | ret offset size => (ret offset size, offset.free ++ size.free)
  | revert offset size => (revert offset size, offset.free ++ size.free)
  | stop => (stop, [])
  | limit b p n => (limit b p n, p.free ++ n.free)
  | panic code => (panic code, [])
  | bubble => (bubble, [])
  | deploy => (deploy, [])

/-- The code without the bindings nothing reads. -/
def dead (code : Code) : Code := code.sweep.1

end Omegyu.Ir.Code
