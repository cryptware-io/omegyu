import Tests.Handshake
import Omegyu.Std.Security.Lock

/-!
# Independent channels on one host

The same peer handles two requests during a single transaction. The
first credits an account. The second returns a quote. Trying the wrong
callback while the other channel is active must fail.
-/

namespace Tests.Ownership

open Omegyu Omegyu.Std Omegyu.Dsl Omegyu.Check Tests.Handshake

structure IQuote where
  quote (terms : U256) : Call U256
  deriving Interface

def pricing : Std.Handshake where
  id := "example.pricing"
  settle terms := pure (terms + 1)

def ports := [channel.port ICallback.accept.sig, pricing.port IQuote.quote.sig]

def combined : IHost.Impl.Given Address where
  start
  twice terms := do
    let target ← immutable
    let amount ← start terms
    pricing.run target amount IPeer.reenter.sig (amount, ())
  credit := ledger.credit.load

def pair : Contract := (Std.Handshake.installAll ports combined.module).deployed "TwoChannels" init

theorem creditInstalled : channel.Installed pair := {}
theorem pricingInstalled : pricing.Installed pair := {}

-- A settlement with access to another channel is rejected when combined.
private def cross : Std.Handshake where
  id := "example.cross"
  settle amount := do
    channel.frame.ref.snd ≔ amount
    pure amount

example : True := by
  fail_if_success
    have := (Std.Handshake.installAll
      [channel.port ICallback.accept.sig, cross.port IQuote.quote.sig] ordinary.module).deployed
      "CrossSettlement" init
  trivial

def provider : IPeer.Impl where
  request terms := branch (Expr.eq terms 7)
    ((IQuote.Handle.mk caller).quote terms)
    ((ICallback.Handle.mk caller).accept terms)
  reenter terms := branch (Expr.eq terms 8)
    ((ICallback.Handle.mk caller).accept terms)
    ((IQuote.Handle.mk caller).quote terms)

def partner : Contract := provider.module.deployed "TwoChannelPeer"

def scenario : Test :=
  { name := "independent channels guard each other"
    check := do
      let user : Address := 0xa11ce
      let a : Address := 0x100
      let b : Address := 0x200
      let net ← Net.new.deploy partner user b ()
      let net ← net.deploy pair user a (b, ())
      let (net, first) ← net.call user a IHost.twice.sig (5, ())
      expect "second callback" first (.returned (wordBytes [6]))
      let (net, wrong) ← net.call user a IHost.twice.sig (7, ())
      expect "second during first" wrong (.reverted (Failure.error Std.Handshake.Error.Busy.decl []).data)
      let (net, wrong) ← net.call user a IHost.twice.sig (3, ())
      expect "first during second" wrong (.reverted (Failure.error Std.Handshake.Error.Busy.decl []).data)
      let (_, last) ← net.call user a IHost.twice.sig (4, ())
      expect "rollback and reuse" last (.returned (wordBytes [10])) }

private def aliasFrame : Root (.prod (.value .u256) (.value .u256)) :=
  { name := "example.credit", region := .transient }

private def installedWith (extra : Method Address) : Module Address :=
  channel.install ICallback.accept.sig (ordinary.module ++ .ofMethods [extra])

private def corrupt : Method Address :=
  .procedure "corrupt" [] (aliasFrame.ref.fst.set 1)

private def locked : Module Address := ordinary.module.around Lock.all

-- Two independently constructed owners of the same slot cannot be
-- merged by method append, even when the shapes are identical.
example : True := by
  fail_if_success
    have := Std.Handshake.installAll
      [channel.port ICallback.accept.sig, channel.port IQuote.quote.sig] combined.module
  fail_if_success
    have := (Module.ofMethods (ι := .unit) [channel.entry ICallback.accept.sig,
      channel.entry IQuote.quote.sig]).deployed "Duplicate"
  fail_if_success
    have := (installedWith (.returning "afterRequest" [.u256] .u256 (fun t => do
      let answer ← start t
      channel.frame.ref.snd ≔ t
      pure answer))).deployed "Continuation" init
  fail_if_success
    have := (installedWith (.procedure "arm" [] (channel.openFor caller 0))).deployed "Arm" init
  fail_if_success
    have := (installedWith corrupt).deployed "Alias" init
  fail_if_success
    have := (installedWith (.view "leak" [] .u256 aliasFrame.ref.snd.load)).deployed "Leak" init
  fail_if_success
    have := (installedWith (.procedure "branch" [.bool] (fun b => do
      whenever b do channel.frame.ref.snd ≔ 1))).deployed "Branch" init
  fail_if_success
    have := (installedWith (.returning "delegate" [] .bool
      (delegateCall caller (raw [])))).deployed "Delegate" init
  fail_if_success
    have := (channel.install ICallback.accept.sig ordinary.module ++ .ofMethods [corrupt]).deployed
      "Appended" init
  fail_if_success
    have := (channel.install ICallback.accept.sig ordinary.module).deployed "BadInit"
      (show Constructor [Address] Address from fun a => do
        aliasFrame.ref.snd ≔ 1
        pure a)
  fail_if_success
    have := (channel.install ICallback.accept.sig ordinary.module).deployed "BadReceiver" init
      (receive := Receiver.ofCode (aliasFrame.ref.fst.set 1))
  fail_if_success
    have := (locked ++ .ofMethods [.procedure "unlock" []
      (Lock.default.ref.set (.const false))]).deployed "Unlock" init
  trivial

end Tests.Ownership
