import Omegyu.Std.Security.Handshake.Law
import Omegyu.Std.Security.Restricted
import Omegyu.Dsl.Deriving.Interface
import Omegyu.Compile.Abi
import Omegyu.Check
import Tests.Unit

/-!
# A host, its pinned peer and an authenticated callback

The peer selects different reply paths by the requested number. Replayed
or malformed callbacks must never leave a partial credit on the host.
-/

namespace Tests.Handshake

open Omegyu Omegyu.Std Omegyu.Dsl Omegyu.Check

structure ICallback where
  accept (terms : U256) : Call U256
  deriving Interface

structure IRelay where
  forward (target : Address) (terms : U256) : Call U256
  deriving Interface

structure IPeer where
  reenter (terms : U256) : Call U256
  request (terms : U256) : Call U256
  deriving Interface

structure IHost where
  start (terms : U256) : Call U256
  twice (terms : U256) : Call U256
  credit : View U256
  deriving Interface

structure Ledger where
  credit : U256
  deriving Storable

def ledger : StoreOf Ledger := Store.root _

def channel : Std.Handshake where
  id := "example.credit"
  settle terms := do
    ledger.credit += terms
    ledger.credit.load

def start : IHost.start.Handler.Given Address := fun terms => do
  let peer ← immutable
  channel.run peer terms IPeer.request.sig (terms, ())

def ordinary : IHost.Impl.Given Address where
  start
  twice terms := do
    let _ ← start terms
    start terms
  credit := ledger.credit.load

def init : Constructor [Address] Address := fun peer => pure peer

def host : Contract :=
  (channel.install ICallback.accept.sig ordinary.module).deployed "HandshakeHost" init

theorem installed : channel.Installed host := {}

def forwarding : IRelay.Impl where
  forward target terms := (ICallback.Handle.mk target).accept terms

def relay : RestrictedContract :=
  (forwarding.module.deployed "HandshakeRelay").restrict (rules := [
    .on IRelay.forward.sig fun _ target _ => .methods target [ICallback.accept.sig] ])

def remote : IPeer.Impl.Given Address where
  reenter terms := (ICallback.Handle.mk caller).accept terms
  request terms := do
    let reply := (ICallback.Handle.mk caller).accept
    branch (Expr.eq terms 1) (pure 42) do
      whenever (Expr.eq terms 7) do
        let other ← immutable
        let _ ← (IRelay.Handle.mk other).forward caller terms
        pure ()
      whenever (Expr.eq terms 8) do
        let _ ← (IHost.Handle.mk caller).start terms
        pure ()
      let actual ← reply (.ite (Expr.eq terms 2) 3 terms)
      whenever (Expr.eq terms 3) do
        let _ ← reply terms
        pure ()
      return .ite (Expr.eq terms 4) (actual + 1) actual

def peer : Contract := remote.module.deployed "HandshakePeer" init

/-- Exercise a call back to the authorized peer inside settlement. -/
def nesting : Std.Handshake where
  id := "example.nested"
  settle terms := branch (Expr.eq terms 9)
    ((IPeer.Handle.mk caller).reenter terms) (pure terms)

def nested : IHost.Impl.Given Address where
  start terms := do
    let target ← immutable
    nesting.run target terms IPeer.request.sig (terms, ())
  twice terms := pure terms
  credit := ordinary.credit

def nestedHost : Contract :=
  (nesting.install ICallback.accept.sig nested.module).deployed "NestedHost" init

example : True := by
  fail_if_success
    have := channel.install IHost.credit.sig ordinary.module
  fail_if_success
    have : channel.Installed (ordinary.module.deployed "Bypass" init) :=
      { owner := .head _, placed := .head _ }
  trivial

def scenario : Test :=
  { name := "handshake: authenticated receipt, missing callback, wrong terms, replay, mismatch and reuse"
    check := do
      let user : Address := 0xa11ce
      let a : Address := 0x100
      let b : Address := 0x200
      let proxy : Address := 0x300
      let net ← Net.new.deploy relay user proxy ()
      let net ← net.deploy peer user b (proxy, ())
      let net ← net.deploy host user a (b, ())
      let (net, paid) ← net.call user a IHost.start.sig (5, ())
      expect "receipt" paid (.returned (wordBytes [5]))
      let (net, repeated) ← net.call user a IHost.twice.sig (6, ())
      expect "same transaction reuse" repeated (.returned (wordBytes [17]))
      let (net, direct) ← net.call b a ICallback.accept.sig (7, ())
      expect "no outstanding request" direct
        (.reverted (Failure.error Std.Handshake.Error.UnauthorizedCallback.decl []).data)
      let mut current := net
      for (n, err) in [(1, Std.Handshake.Error.MissingCallback.decl),
          (2, Std.Handshake.Error.WrongTerms.decl), (3, Std.Handshake.Error.UnauthorizedCallback.decl),
          (4, Std.Handshake.Error.WrongReceipt.decl),
          (7, Std.Handshake.Error.UnauthorizedCallback.decl),
          (8, Std.Handshake.Error.Busy.decl)] do
        let (next, result) ← current.call user a IHost.start.sig (n, ())
        expect "failure" result (.reverted (Failure.error err []).data)
        current := next
      let deployed ← current.deploy nestedHost user 0x400 (b, ())
      let (deployed, first) ← deployed.call user 0x400 IHost.start.sig (5, ())
      expect "nested host control" first (.returned (wordBytes [5]))
      let (finished, replay) ← deployed.call user 0x400 IHost.start.sig (9, ())
      expect "during settlement" replay
        (.reverted (Failure.error Std.Handshake.Error.UnauthorizedCallback.decl []).data)
      let (_, final) ← finished.call user a IHost.credit.sig ()
      expect "no leaked credit" final (.returned (wordBytes [17])) }

end Tests.Handshake
