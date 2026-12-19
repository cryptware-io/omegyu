import Tests.Handshake
import Omegyu.Compile.Law.Sound.Installed
import Omegyu.Logic.Abi
import Omegyu.Logic.Derive
import Omegyu.Logic.Wire

/-!
# A successful request credits the host exactly once

Well-typed mutations with passing controls

* Swapping the order of two routes broke `routes`. Binding the zero
  address in the constructor broke `constructor_peer`.
* Adding one regardless of the amount or returning the amount instead
  of the new balance broke `credit_issued`.
* Opening for the caller, opening with the wrong amount, forwarding
  zero, changing the selector or adding one to the calldata argument
  broke `start_call`.
* Changing the input to the installed machine call broke
  `installed_credit`. Changing the constructor argument in the creation
  bytes broke `deploy_credit`.

The replacement-write trial lost a tactic binder and an incremented
outbound argument hit Lean's heartbeat limit. Neither is counted as a
rejection. The constant amount trials above were checked separately.
-/

namespace Tests.Handshake

open Omegyu Omegyu.Dsl

theorem routes : host.methods.map Method.sig =
    [IHost.start.sig, IHost.twice.sig, IHost.credit.sig, ICallback.accept.sig] ∧
    host.receive = none := ⟨rfl, rfl⟩

theorem constructor_peer (ctx : Context) (s after : State) (target : Address)
    (ok : host.deploy ctx (wordBytes [target.toWord]) s = .ok after) :
    after.immutables = [target.toWord] := by
  have args : Values.decode host.ctorParams [target.toWord] = some (target, ()) := by
    exact Values.decode_encode [.address] (target, ()) [] (by decide)
      (by change 32 * 1 < 2 ^ 256; decide)
  unfold Contract.deploy at ok
  rw [Compile.Sim.read_wordBytes, args] at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok <;> cases ok
  rfl

def credit (s : State) : U256 := (s.root Ledger).credit

theorem credit_issued {ι : Operand} (s post : State) (target : Address) (terms receipt : U256)
    (done : channel.Issued (ι := ι) target terms receipt s.storage post.storage) :
    receipt = credit s + terms ∧ credit post = receipt ∧
      (credit s).toNat + terms.toNat < 2 ^ 256 := by
  obtain ⟨ctx, before, after, _, init, final, _, _, ok⟩ := done
  have pre : credit before = credit s := by
    change State.read before .persistent _ _ .u256 = State.read s .persistent _ _ .u256
    simp [State.read, State.region, init]
  have result : credit after = credit post := by
    change State.read after .persistent _ _ .u256 = State.read post .persistent _ _ .u256
    simp [State.read, State.region, final]
  rw [← pre, ← result]
  simp only [channel, ledger, evm_simp] at ok
  obtain ⟨_, success, eq⟩ := ok
  rcases success with ⟨bound, eq'⟩ | ⟨_, bad⟩
  · cases eq'
    rw [State.read_write_same _ _ _ _ _ _ (by trivial)] at eq
    cases eq
    refine ⟨rfl, ?_, bound⟩
    exact State.read_write_same _ _ _ _ _ _ (by trivial)
  · contradiction

def request (terms : U256) : ByteArray :=
  selectorBytes IHost.start.sig.name IHost.start.sig.params ++ wordBytes [terms]

theorem start_call {out : Compile.Compiled}
    (compiled : ∃ share, Compile.compile host share = .ok out)
    (w : World) (contracts : w.Contracts) (ctx : Context) (depth : Nat)
    (atHost : w.code ctx.self = some host.respond) (callee : ctx.oracle = w.oracle depth)
    (target : Address) (terms : U256) (s post : State) (bytes : ByteArray)
    (ok : host.call { ctx with callvalue := 0, immutables := [target.toWord] }
      (request terms) s = .ok (bytes, post)) :
    bytes = wordBytes [credit post] ∧ credit post = credit s + terms ∧
      (credit s).toNat + terms.toNat < 2 ^ 256 ∧
      channel.status post = 0 ∧ channel.data post = 0 ∧
      channel.Issued (ι := host.immutables) target terms (credit post) s.storage post.storage ∧
      channel.Contacted { ctx with callvalue := 0, immutables := [target.toWord] }
        target terms IPeer.request.sig (.var terms, ()) (credit post) := by
  obtain ⟨share, compiled⟩ := compiled
  let c := { ctx with callvalue := 0, immutables := [target.toWord] }
  have distinct := Compile.compiled_distinct compiled (sig := IHost.start.sig)
    (by rw [routes.1]; exact .head _)
  rw [request, host.call_answer IHost.start.sig [terms] c s distinct (by intro _ _ eq; cases eq)] at ok
  let m : Method host.immutables := (IHost.start.sig.implement start).around channel.idle
  have args : Values.decode m.params [terms] = some (terms, ()) :=
    Values.decode_encode [.u256] (terms, ()) [] (by decide) (by change 32 * 1 < 2 ^ 256; decide)
  unfold Contract.answer at ok
  simp only [show host.methods.find? IHost.start.sig.reaches = some m from rfl, args,
    show c.callvalue = 0 from rfl, show IHost.start.sig.view = false from rfl,
    ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte] at ok
  let frame := { c with input := (Request.method IHost.start.sig [terms]).data }
  cases ran : m.call (terms, ()) frame s with
  | error e => rw [ran] at ok; cases ok
  | ok pair =>
    obtain ⟨v, state⟩ := pair
    rw [ran] at ok
    cases ok
    change (channel.guardIdle (Code.stmt (start (.var terms)).toStmt)).toStmt.run frame s =
      .ok (v, state) at ran
    have read : Ty.address.decode frame.immutables = target :=
      Ty.decode_encode .address target (by trivial)
    simp only [Std.Handshake.guardIdle, Std.Handshake.whenIdle, start, immutable,
      Operand.NamedAt.named, Operand.Named.named, evm_simp, read] at ran
    rcases ran with ⟨_, ⟨r, after⟩, success, eq⟩ | ⟨_, bad⟩
    · cases eq
      obtain ⟨_, receipt, cleared, contacted, issued, free, empty, last⟩ :=
        Std.Handshake.run_sound installed w contracts (c := frame) atHost depth callee
          (target := .var target) (peer := target) rfl (t := .var terms) (terms := terms) rfl
          IPeer.request.sig (.var terms, ()) rfl rfl .ret success
      change Except.ok (receipt, cleared) = Except.ok (r, after) at last
      cases last
      obtain ⟨sum, same, fits⟩ := credit_issued s after target terms r issued
      refine ⟨?_, same.trans sum, fits, free, empty, ?_⟩
      · change wordBytes [r] = wordBytes [credit after]
        rw [same]
      · rw [same]
        exact ⟨issued, contacted⟩
    · cases bad

variable {used : Slot.Footprint} {owner : Address}
  {R : Compile.Sim.Models owner} {out : Compile.Compiled} {initial : Evm.World}
  {s : State} {target : Address}

/-- A request to the installed account. The child executions must agree
with their modeled interactions. On a revert all writes roll back. -/
def CreditSound (used : Slot.Footprint) {owner : Address}
    (R : Compile.Sim.Models owner) (target : Address) (s : State) (world : Evm.World) : Prop :=
  ∀ (w : World), w.Contracts → w.code owner = some host.respond →
    ∀ (env : Context) (depth : Nat), env.oracle = w.oracle depth →
    ∀ (terms : U256) (fuel : Nat),
      let ctx := { env with self := owner, callvalue := 0, immutables := [target.toWord] }
      let paid := world.credit owner 0
      let before := { s with balance := s.balance + 0 }
      let msg : Evm.Message :=
        { self := owner, caller := env.caller, origin := env.origin, tx := env.tx
          data := request terms, code := (paid.account owner).code }
      let result := Evm.execute fuel env.toBlock msg paid
      host.Covered used ctx R (Compile.machineChildren env.toBlock msg) msg.data before →
      (∀ bytes, result.outcome = .returned bytes →
        ∃ post, Compile.Represents host used R post result.world ∧
          bytes = wordBytes [credit post] ∧ credit post = credit s + terms ∧
          (credit s).toNat + terms.toNat < 2 ^ 256 ∧
          channel.status post = 0 ∧ channel.data post = 0 ∧
          channel.Issued (ι := host.immutables) target terms (credit post) s.storage
            post.storage ∧
          channel.Contacted ctx target terms IPeer.request.sig (.var terms, ()) (credit post)) ∧
      (∀ bytes, result.outcome = .reverted bytes → result.world = paid)

/-- The guarantee continues to hold on subsequent calls from any
represented state with the same implementation and constructor binding. -/
theorem installed_credit
    (loaded : Compile.Installed host out owner [target.toWord] initial)
    (separates : Hash.Separates Compile.keccakWords used host.layout)
    (represents : Compile.Represents host used R s initial) :
    CreditSound used R target s initial := by
  intro w contracts atHost env depth callee terms fuel ctx paid before msg result covered
  have small : (request terms).size < 2 ^ 64 := by
    rw [request, ByteArray.size_append, size_selectorBytes, size_wordBytes]
    change 4 + 32 * 1 < 2 ^ 64
    decide
  have sound : Compile.Ended paid false (Compile.CallLimit host out env.toBlock msg paid)
      (Compile.Matches host used R paid (host.call ctx (request terms) before)) result :=
    loaded.calls separates represents { env with callvalue := 0 } (request terms) false fuel
      small covered
  generalize result = r at sound ⊢
  obtain ⟨outcome, world⟩ := r
  constructor
  · intro bytes returned
    cases returned
    rcases sound with exhausted | ⟨panic, _⟩ | ⟨static, _⟩ | matched
    · cases exhausted
    · cases panic
    · cases static
    cases source : host.call ctx (request terms) before with
    | error => rw [source] at matched; exact False.elim matched
    | ok pair =>
      obtain ⟨outBytes, post⟩ := pair
      rw [source] at matched
      obtain ⟨eq, related⟩ := matched
      subst bytes
      exact ⟨post, related, start_call loaded.compiled w contracts ctx depth atHost callee
        target terms before post outBytes source⟩
  · intro bytes reverted
    cases reverted
    rcases sound with exhausted | ⟨_, rollback, _⟩ | ⟨static, _⟩ | matched
    · cases exhausted
    · exact rollback
    · cases static
    cases source : host.call ctx (request terms) before with
    | error => rw [source] at matched; exact matched.2
    | ok pair => cases pair; rw [source] at matched; exact False.elim matched

/-- From the creation bytes and encoded peer to a loaded host whose
successful requests obey the credit law. -/
theorem deploy_credit {ctx : Context} {R : Compile.Sim.Models ctx.self}
    {image : ByteArray} {block : Evm.Block} {init : Evm.Message} {share : Bool} {steps : Nat}
    (compiled : Compile.compile host share = .ok out)
    (separates : Hash.Separates Compile.keccakWords used host.layout)
    (code : init.code = out.creation ++ wordBytes [target.toWord]) (facts : Compile.Fits ctx block init)
    (represents : Compile.Represents host used R s initial) (short : init.code.size < 2 ^ 64)
    (noInput : init.data = .empty)
    (ctor : host.CtorCovered used ctx R (Compile.machineChildren block init)
      (wordBytes [target.toWord]) s)
    (returned : (Evm.execute steps block init initial).outcome = .returned image) :
    let world := (Evm.execute steps block init initial).world.installCode ctx.self image
    ∃ after, Compile.Installed host out ctx.self [target.toWord] world ∧
      Compile.Represents host used (R.installed image) after world ∧
      CreditSound used (R.installed image) target after world := by
  intro world
  obtain ⟨after, ok, ready⟩ :=
    (Compile.deploy_call_sound compiled separates code facts represents short noInput ctor steps).2
      image returned
  have loaded := ready.installed
  rw [constructor_peer ctx s after target ok] at loaded
  exact ⟨after, loaded, ready.represents, installed_credit loaded separates ready.represents⟩

end Tests.Handshake
