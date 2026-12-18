import Tests.Factory

/-!
# Constructor results in deployed code

The same init program can install different constants. The immutable
configuration includes constructor arguments, the creator and the
endowment. The counter is separate mutable state.

Isolated mutations with passing controls

| Change | Rejected at |
|---|---|
| Add the seed twice instead of including the endowment | `constructor_config` |
| Drop the counter module | `routes` |
| Select restore as the view signature | `distinct` |
| Read mutable storage before returning the configuration | `covered` |
| Return the total and seed in reverse order | `config_call` |
| Expect the reader's address instead of the creator's | `installed_config` |

Changing only the signature in the proof application timed out during
selector comparison. Changing the signature binding consistently gave
the inventory mismatch recorded above.
-/

namespace Tests.Immutables

open Omegyu Omegyu.Dsl Omegyu.Check Tests.Stateful

structure Config where
  owner : Address
  seed : U256
  total : U256
  deriving Value

section Display

variable (V : Ty → Type) (a : Operand)

/-- info: fun x => x : Config.Expr V → Config.Expr V -/
#guard_msgs in
#check fun x : (Config : Operand).expr V => x

/-- info: fun x => x : Expr V Ty.u256 → Expr V Ty.u256 -/
#guard_msgs in
#check fun x : (U256 : Operand).expr V => x

/-- info: fun x => x : a.expr V → a.expr V -/
#guard_msgs in
#check fun x : a.expr V => x

end Display

-- Source types determine the projection namespace in both positions.
example : Action [Config] U256 := fun c => pure c.total

structure IConfig where
  config : View Config
  restore : Call Unit
  deriving Interface

structure ICopy where
  copy (record : Config) : View Config
  deriving Interface

example : ICopy.copy.Handler := fun c => do
  return .mk c.owner c.seed c.total

example : ICopy.copy.On Count := fun s c => do
  return .mk c.owner c.seed (c.total + (← s.count.load))

def settings : IConfig.Impl where
  config := immutable Config
  restore := do
    let c ← immutable Config
    state.count ≔ c.total

def configure : Action [U256] Config := fun seed => do
  state.count += seed
  return .mk caller seed (seed + callvalue)

-- At each boundary Lean needs the source name to resolve field notation.
example : Action.On Count [Config] U256 := fun s c => do
  let installed ← immutable Config
  let initial ← configure c.seed
  let chosen ← if caller == c.owner then pure installed else pure initial
  let saved ← chosen.withSeed c.seed
  let final ← forRange c.seed saved fun i acc => pure (acc.withSeed (acc.seed + i))
  s.count ≔ final.seed
  return final.total

example (other : IConfig.Handle V) : Code V (Expr V .address) := do
  let t ← other.config
  return t.owner

example : Action [] U256 := do
  let c ← Config.mk 0 1 2
  return c.total

-- A raw statement must run once even when its result is discarded.
example (x : Stmt V .u256) (step : Stmt V .unit) :
    (show Code V (Expr V .u256) from do
      let a ← x
      step
      let _ ← x
      return a + a) =
    (do
      let a ← Code.stmt x
      Code.exec step
      let _ ← Code.stmt x
      return a + a) := rfl

example (x : Stmt V .u256) : Code V (Expr V .u256) := x
example : Action [] Bytes4 := do 0xffffffff
example : Action [U256] U256 := fun x => do
  (if x == 0 then 0 else x - 1)
example : Formula [] (.fixed 17 : Ty) := 0x010203
example : Formula [] Bytes32 := 0

example : True := by
  fail_if_success
    have : Action [] Bytes4 := do return 0x100000000
  fail_if_success
    have : Action [U32] Bytes4 := fun x => do return x
  fail_if_success
    have : ICopy.copy.Handler := fun c => do return .mk c.seed c.total c.total
  trivial

structure Envelope where
  config : Config
  deriving Value

example : Formula [Envelope] U256 := fun p => p.config.seed

inductive Source where
  | installed
  | supplied (config : Config)
  deriving Value

example : Action [Source] U256 := fun src => do
  let policy ← src
  policy.cases {
    installed := do
      let c ← immutable Config
      pure c.seed
    supplied := fun c => pure c.total }

def contract : Contract :=
  (counting.module ++ settings.module).deployed "ConfiguredCounter" configure
    (ctorPayable := true) (layout := .use counter.layout)

-- The deployment API infers both sides of the constructor signature.
example : contract.ctorParams = [.u256] ∧ contract.ctorResult = Ty.of Config := ⟨rfl, rfl⟩
example : counter.ctorParams = [] ∧ counter.ctorResult = .unit := ⟨rfl, rfl⟩

/-- Even with prior counter state, a successful constructor binds the original
caller, seed and checked sum of seed and endowment. -/
theorem constructor_config (ctx : Context) (s after : State) (seed : U256)
    (ok : contract.deploy ctx (wordBytes [seed]) s = .ok after) :
    after.immutables = [ctx.caller.toWord, seed, seed + ctx.callvalue] ∧
      seed.toNat + ctx.callvalue.toNat < 2 ^ 256 := by
  have args : Values.decode contract.ctorParams [seed] = some (seed, ()) := by
    exact Values.decode_encode [.u256] (seed, ()) [] (by decide)
      (by change 32 * 1 < 2 ^ 256; decide)
  unfold Contract.deploy at ok
  rw [Compile.Sim.read_wordBytes, args] at ok
  simp only [show contract.ctorPayable = true from rfl, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  · rename_i pair ran
    cases ok
    change ((configure (.var seed)).toStmt.run {ctx with input := .empty} s) = .ok pair at ran
    simp only [configure, state, Code.stmt, Code.exec,
      bind, pure, Config.Expr.mk, evm_simp] at ran
    simp only [Except.bind, Except.pure] at ran
    by_cases fits : seed.toNat + ctx.callvalue.toNat < 2 ^ 256
    · simp only [ite_eq_left fits] at ran
      split at ran <;> cases ran
      exact ⟨rfl, fits⟩
    · simp only [ite_eq_right fits] at ran
      split at ran <;> cases ran

/-- The ABI selector of the installed view. -/
def configData : ByteArray := selectorBytes IConfig.config.sig.name IConfig.config.sig.params

/-- All entry points supplied to runtime dispatch, including mutability. -/
theorem routes : contract.methods.map Method.sig =
    [ICounter.next.sig, IConfig.config.sig, IConfig.restore.sig] ∧ contract.receive = none :=
  ⟨rfl, rfl⟩

private theorem distinct {out : Compile.Compiled}
    (compiled : ∃ share, Compile.compile contract share = .ok out) :
    ∀ m ∈ contract.methods,
      m.selector = selector IConfig.config.sig.name IConfig.config.sig.params →
        IConfig.config.sig.reaches m := by
  obtain ⟨share, compiled⟩ := compiled
  apply Compile.compiled_distinct compiled (sig := IConfig.config.sig)
  rw [routes.1]
  exact .tail _ (.head _)

private theorem covered {out : Compile.Compiled}
    (compiled : ∃ share, Compile.compile contract share = .ok out)
    (ctx : Context) (s : State) (used : Slot.Footprint)
    (R : Compile.Sim.Models ctx.self) (children : Ir.Children) :
    contract.Covered used ctx R children configData s := by
  have size : configData.size = 4 := size_selectorBytes _ _
  constructor
  · intro empty; omega
  · intro _ m found _ args _
    rw [show configData.extract 0 4 = configData by rw [← size, ByteArray.extract_zero_size],
      configData, ofBytes_selectorBytes,
      contract.route_selector IConfig.config.sig (distinct compiled)] at found
    cases found
    exact ⟨trivial, fun _ _ _ => trivial⟩

/-- The routed view returns the tuple without changing the source state. -/
theorem config_call {out : Compile.Compiled}
    (compiled : ∃ share, Compile.compile contract share = .ok out)
    (ctx : Context) (s : State) (owner : Address) (seed total : U256) :
    contract.call { ctx with callvalue := 0, immutables := [owner.toWord, seed, total] }
      configData s = .ok (wordBytes [owner.toWord, seed, total], s) := by
  have view : ∀ m ∈ contract.methods.find? IConfig.config.sig.reaches,
      IConfig.config.sig.view → m.mutability = .view := by
    intro m found _
    cases found
    rfl
  have result := contract.call_answer IConfig.config.sig []
    { ctx with callvalue := 0, immutables := [owner.toWord, seed, total] } s (distinct compiled) view
  rw [wordBytes_nil, ByteArray.append_empty] at result
  refine result.trans ?_
  let value : contract.ctorResult.denote := (owner, seed, total, ())
  change Except.ok (wordBytes (contract.ctorResult.encode
    (contract.ctorResult.decode (contract.ctorResult.encode value))), s) = _
  rw [Ty.decode_encode _ _ (Ty.fits_of_static _ _ contract.fixed)]
  rfl

/-- Apply the two witnesses from `Compile.deploy_call_sound` to the actual
installed code. An arbitrary reader sees the creator, seed and funded
total, even if the reader supplies different context words. -/
theorem installed_config {used : Slot.Footprint} {ctx : Context} {s : State}
    {seed : U256} {out : Compile.Compiled} {R : Compile.Sim.Models ctx.self}
    {initial : Evm.World} {image : ByteArray} {block : Evm.Block} {init : Evm.Message}
    {share : Bool} {steps : Nat}
    (compiled : Compile.compile contract share = .ok out)
    (separates : Hash.Separates Compile.keccakWords used contract.layout)
    (code : init.code = out.creation ++ wordBytes [seed]) (facts : Compile.Fits ctx block init)
    (represents : Compile.Represents contract used R s initial) (short : init.code.size < 2 ^ 64)
    (noInput : init.data = .empty)
    (ctor : contract.CtorCovered used ctx R (Compile.machineChildren block init) (wordBytes [seed]) s)
    (returned : (Evm.execute steps block init initial).outcome = .returned image)
    (env : Context) (fuel : Nat) :
    let world := (Evm.execute steps block init initial).world
    let paid := (world.installCode ctx.self image).credit ctx.self 0
    let msg : Evm.Message :=
      { self := ctx.self, caller := env.caller, origin := env.origin, tx := env.tx
        data := configData, static := true, code := (paid.account ctx.self).code }
    let expected := wordBytes [ctx.caller.toWord, seed, seed + ctx.callvalue]
    Compile.Ended paid true (Compile.CallLimit contract out env.toBlock msg paid)
      (fun r => r.outcome = .returned expected)
      (Evm.execute fuel env.toBlock msg paid) := by
  intro world paid msg expected
  obtain ⟨after, ok, ready⟩ :=
    (Compile.deploy_call_sound compiled separates code facts represents short noInput ctor steps).2
      image returned
  have small : configData.size < 2 ^ 64 := by rw [configData, size_selectorBytes]; decide
  have ends := ready.calls { env with callvalue := 0 } configData true fuel small
    (covered ready.installed.compiled _ _ _ _ _)
  let callCtx := { env with self := ctx.self, callvalue := 0, immutables := after.immutables }
  let credited := { after with balance := after.balance + 0 }
  have reply : contract.call callCtx configData credited = .ok (expected, credited) := by
    unfold callCtx
    rw [(constructor_config ctx s after seed ok).1]
    exact config_call ready.installed.compiled { env with self := ctx.self } credited _ _ _
  change Compile.Ended paid true (Compile.CallLimit contract out env.toBlock msg paid)
    (Compile.Matches contract used (R.installed image) paid
      (contract.call callCtx configData credited))
      (Evm.execute fuel env.toBlock msg paid) at ends
  rw [reply] at ends
  generalize Evm.execute fuel env.toBlock msg paid = r at ends ⊢
  rcases ends with ex | panic | refused | success
  · exact .inl ex
  · exact .inr (.inl panic)
  · exact .inr (.inr (.inl refused))
  · obtain ⟨o, w⟩ := r
    cases o with
    | returned data => exact .inr (.inr (.inr (congrArg Evm.Outcome.returned success.1)))
    | _ => exact False.elim success

/-- A dynamic result would install memory pointers into the runtime. -/
example : True := by
  fail_if_success
    have : Contract := counting.module.deployed "Invalid" (show Action [] Bytes from pure (raw []))
  trivial

/-- A mismatched runtime read and even a correctly typed read before
installation are rejected when constructing the contract. -/
example : True := by
  fail_if_success
    have : Contract := settings.module.deployed "WrongType" (show Action [] U256 from pure 0)
  fail_if_success
    have : Contract := counting.module.deployed "TooEarly" (show Action [] U256 from immutable U256)
  fail_if_success
    have : Contract := counting.module.deployed "BadReceiver" (show Action [] U256 from pure 7)
      (receive := some ⟨.bind (.immutable .address) fun _ => .ret (.const ()), []⟩)
  trivial

structure IHost where
  reset : Call U256
  deriving Interface

/-- Delegation is restricted to the installed implementation and the
restore method. Both implementations place the counter at the same slot. -/
def host : IHost.Impl where
  reset := do
    let target ← immutable Address
    let data := selectorBytes IConfig.restore.sig.name IConfig.restore.sig.params
    let ok ← delegateCall target (raw data.data.toList)
    requireElse ok (panicWith 0x01)
    state.count.load

def implementation : Action [Address] Address := fun target => pure target

def proxy : Contract := host.module.deployed "CounterHost" implementation

/-- The result alone fills the entire EIP-170 limit. -/
def tooLarge : Contract :=
  (Module.ofMethods []).deployed "TooLarge"
    (show Action [] (Vector U256 768) from
      pure (.const ⟨List.replicate 768 0, List.length_replicate⟩))

def installations : Test :=
  { name := "Direct, child and delegated calls read the executing code's constructor values"
    check := do
      match Compile.compile tooLarge with
      | .ok _ => throw "runtime size check omitted the immutable suffix"
      | .error why => unless why.contains "EIP-170" do throw why
      let standalone ← Check.deploy contract alice counterAt (wordBytes [7]) 3
      let (_, reply) ← Check.call standalone askerAt configData
      expect "standalone read" reply (.returned (wordBytes [alice.toWord, 7, 10]))
      for share in [false, true] do
        let compiled ← Compile.compile contract share
        let net ← (Net.new.fund alice 10).deploy contract alice counterAt (7, ()) 3
          (share := share)
        let words := [alice.toWord, 7, 10]
        expect "direct values" (net.chain.accounts counterAt).immutables words
        expect "direct image" (net.world.account counterAt).code
          (compiled.runtime ++ wordBytes words)
        let (net, first) ← net.call alice counterAt ICounter.next.sig ()
        expect "direct counter" first (.returned (wordBytes [8]))
        expect "still installed" (net.chain.accounts counterAt).immutables words
        let (net, read) ← net.call askerAt counterAt IConfig.config.sig ()
        expect "direct read" read (.returned (wordBytes words))
        let (net, _) ← net.call alice counterAt IConfig.restore.sig ()
        let (_, restored) ← net.call alice counterAt ICounter.next.sig ()
        expect "direct restoration" restored (.returned (wordBytes [11]))
        let net ← Net.new.deploy Factory.contract alice counterAt () (share := share)
        let (net, init) ← (net.fund counterAt 10).prepare contract (7, ()) share
        let (net, child) ← Factory.attempt net init (some 42) 5
        let words := [counterAt.toWord, 7, 12]
        expect "child values" (net.chain.accounts child).immutables words
        expect "child image" (net.world.account child).code
          (compiled.runtime ++ wordBytes words)
        let (net, first) ← net.call alice child ICounter.next.sig ()
        expect "child counter" first (.returned (wordBytes [8]))
        let (net, read) ← net.call alice child IConfig.config.sig ()
        expect "child read" read (.returned (wordBytes words))
        let net ← net.deploy proxy alice askerAt (child, ()) (share := share)
        let (net, answer) ← net.call alice askerAt IHost.reset.sig ()
        expect "delegated read" answer (.returned (wordBytes [12]))
        expect "host storage" (net.world.sload askerAt (BitVec.ofNat 256 (Layout.namespaceSlot (Named.name Count)))) 12
        let (_, second) ← net.call alice child ICounter.next.sig ()
        expect "child storage independent" second (.returned (wordBytes [9])) }

end Tests.Immutables
