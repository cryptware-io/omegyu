import Examples.Access.ManagedLimit.Requests
import Tests.Stateful

/-! A deterministic authority that validates the exact request and calls back.

On Prague Anvil the test authority used 494 runtime bytes and 160,149 gas
to deploy. Two direct `canCall` transactions each cost 23,410 gas.
-/

namespace Tests.AccessManaged

open Omegyu Omegyu.Check Omegyu.Std Omegyu.Dsl Tests.Stateful Examples.ManagedLimit

def trader : Address := 0x78

def request : Bytes :=
  ((Request.method ILimit.setLimit.sig [42]).data.data.toList ++ [1, 2, 3])

def mock : IAccessManager.Impl where
  canCall account target id := do
    let set := ILimit.setLimit.sig
    requireElse (target == caller && id == .const ((selector set.name set.params).setWidth 32))
      (panicWith 1)
    if account == alice then return (true, 0)
    if account == trader then return (false, 60)
    return (false, 0)
  consumeScheduledOp account data := do
    requireElse (account == .const trader && data == raw request) (panicWith 2)
    let flag ← (IAccessManaged.Handle.mk caller).isConsumingScheduledOp
    requireElse (flag == .const Std.AccessManaged.magic) (panicWith 3)

def authority := mock.module.deployed "TestManager"

def scenario : Test :=
  { name := "managed writes check the installed selector, exact calldata and callback flag"
    check := do
      let net ← Net.new.deploy authority alice counterAt ()
      let net ← net.deploy Examples.ManagedLimit.contract alice askerAt (counterAt, ())
      let (net, direct) ← net.call alice askerAt ILimit.setLimit.sig (7, ())
      expect "immediate" direct (.returned .empty)
      let (net, denied) ← net.call 0x123 askerAt ILimit.setLimit.sig (8, ())
      let error := Std.AccessManaged.Error.AccessManagedUnauthorized.decl
      expect "unauthorized" denied (.reverted (Failure.error error [0x123]).data)
      let (net, bad) ← net.call trader askerAt ILimit.setLimit.sig (42, ())
      expect "missing trailing bytes" bad (.reverted (Failure.panic 2).data)
      let (net, prev) ← net.call trader askerAt ILimit.limit.sig ()
      expect "unchanged" prev (.returned (wordBytes [7]))
      let (net, scheduled) ← net.transact trader askerAt (.raw request)
      expect "consumption" scheduled (.returned .empty)
      let (net, after) ← net.call trader askerAt ILimit.limit.sig ()
      expect "updated" after (.returned (wordBytes [42]))
      let (_, idle) ← net.call trader askerAt IAccessManaged.isConsumingScheduledOp.sig ()
      expect "idle" idle (.returned (wordBytes [0])) }

section
open Examples.ManagedLimit.Requests

/-- A policy must classify each installed write on one side.
An accidental view, a missing handler and a foreign signature all fail. -/
example : True := by
  let app : Module .unit := Examples.ManagedLimit.impl.module ++ Requests.impl.module
  let set := ILimit.setLimit.sig
  let ask := IRequests.requestLimit.sig
  have : Std.AccessManaged.Writes app := { restricted := [set], publicWrites := [ask] }
  have : Std.AccessManaged.Writes app := { restricted := [ask, set] }
  fail_if_success
    have : Std.AccessManaged.Writes app := { restricted := [set] }
  fail_if_success
    have : Std.AccessManaged.Writes app := { restricted := [set, ask], publicWrites := [ask] }
  fail_if_success
    have : Std.AccessManaged.Writes app := { restricted := [set, ask, ILimit.limit.sig] }
  fail_if_success
    have : Std.AccessManaged.Writes app :=
      { restricted := [set, ask], publicWrites := [IAccessManaged.setAuthority.sig] }
  trivial

def mixed : Test :=
  { name := "managed and public writes on the same deployed module"
    check := do
      let net ← Net.new.deploy authority alice counterAt ()
      let net ← net.deploy Requests.contract alice askerAt (counterAt, ())
      let (net, direct) ← net.call alice askerAt ILimit.setLimit.sig (7, ())
      expect "authorized" direct (.returned .empty)
      let (net, proposed) ← net.call 0x123 askerAt IRequests.requestLimit.sig (11, ())
      expect "public request" proposed (.returned .empty)
      let (net, denied) ← net.call 0x123 askerAt ILimit.setLimit.sig (11, ())
      let error := Std.AccessManaged.Error.AccessManagedUnauthorized.decl
      expect "request grants no authority" denied (.reverted (Failure.error error [0x123]).data)
      let (_, prev) ← net.call 0x123 askerAt ILimit.limit.sig ()
      expect "unchanged" prev (.returned (wordBytes [7])) }

end

end Tests.AccessManaged
