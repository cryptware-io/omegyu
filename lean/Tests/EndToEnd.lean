import Omegyu.Compile.Law.Sound
import Omegyu.Std.ERC.Token
import Tests.Stateful
import Tests.Abi
import Tests.Stored
import Omegyu.Std.ERC.Vault

/-!
# From source to bytecode for tokens, calls, a vault and recursive storage

Every contract uses the same two theorems. A path without external calls
has no oracle obligations. The unshared token also has independent checks
that its compiled runtime and constructor contain no external calls.

What remains are the premises of every call: the hash separates the inputs
the run hashes, the block and the message carry the context's facts, the
world represents the state, the call data or creation code is shorter than
`2 ^ 64` bytes, and the oracle describes external calls.
-/

namespace Tests.EndToEnd

open Omegyu
open Omegyu.Compile (Fits Represents Ended Matches Deployed compile
  lowered slots runtime creation)

/-- The token. -/
abbrev token : Contract := Omegyu.Std.Token.contract

/-- Lowering must succeed and the result must call no other account. -/
def quietly (r : Except String (Ir.Code × Nat)) : Bool :=
  match r with
  | .ok (program, _) => !program.calls
  | .error _ => false

/-- The unshared runtime code of the token calls no other account. -/
theorem token_quiet : quietly (lowered (slots token) (runtime token) false) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
/-- The unshared creation code of the token calls no other account. -/
theorem token_quietCreation (size : Nat) :
    quietly (lowered (slots token) (creation token size) false) = true := by
  change quietly (lowered (slots token) (creation token 0) false) = true
  decide +kernel

/-- The compiled token runs a call on the machine as the token does, or
exhausts. -/
theorem token_call_sound {share : Bool} {out : Compile.Compiled}
    (compiled : compile token share = .ok out)
    {used : Slot.Footprint}
    (separates : Hash.Separates Compile.keccakWords used token.layout) {ctx : Context} {st : State}
    {block : Evm.Block} {msg : Evm.Message} {world : Evm.World} (code : msg.code = out.runtime)
    (empty : ctx.immutables = [])
    (facts : Fits ctx block msg)
    {R : Compile.Sim.Models ctx.self}
    (represents : Represents token used R st world)
    (small : msg.data.size < 2 ^ 64)
    (covered : token.Covered used ctx R (Compile.machineChildren block msg) msg.data st)
    (fuel : Nat) :
    Ended world msg.static (Compile.CallLimit token out block msg world)
      (Matches token used R world (token.call ctx msg.data st))
      (Evm.execute fuel block msg world) :=
  Compile.call_sound compiled separates (by rw [code, empty, wordBytes_nil, ByteArray.append_empty])
    ⟨(), empty⟩ facts represents small covered fuel

/-- The compiled token deploys on the machine as the token does, returning
its runtime code, or exhausts. -/
theorem token_deploy_sound {share : Bool} {out : Compile.Compiled}
    (compiled : compile token share = .ok out)
    {used : Slot.Footprint}
    (separates : Hash.Separates Compile.keccakWords used token.layout) {ctx : Context} {st : State}
    {block : Evm.Block} {msg : Evm.Message} {world : Evm.World} {args : ByteArray}
    (code : msg.code = out.creation ++ args) (facts : Fits ctx block msg)
    {R : Compile.Sim.Models ctx.self}
    (represents : Represents token used R st world) (small : msg.code.size < 2 ^ 64)
    (noInput : msg.data = .empty)
    (covered : token.CtorCovered used ctx R (Compile.machineChildren block msg) args st)
    (fuel : Nat) :
    Ended world msg.static (Compile.DeployLimit token out block msg world)
      (Deployed token used R world out.runtime (token.deploy ctx args st))
      (Evm.execute fuel block msg world) :=
  Compile.deploy_sound compiled
    separates code facts represents small noInput covered fuel

/-! ## Calling another account twice

The asker passes its first call's resulting world to the second. Its
oracle must describe the actual counter, including any callbacks. -/

open Stateful Compile.Sim

/-- A payment that cannot reach the recipient needs no oracle behaviour. -/
example {ι : Operand} (ctx : Context) (children : Ir.Children) (W : State → Ir.Machine → Prop)
    (st : State) (to : Address) (value : U256) (low : st.balance < value) :
    (Stmt.transfer (ι := ι) (.const to) (.const value)).Covered (fun _ _ _ _ _ => False)
      (Interacts W ctx children) ctx st := by
  intro a ha e he
  cases ha
  cases he
  have nz : value ≠ 0#256 := by
    rintro rfl
    exact Nat.not_lt_zero _ (BitVec.lt_def.mp low)
  intro made payment
  simp [State.calling, mode, Ir.CallKind.noTransfer, State.pay, State.record, nz, low] at payment

/-- Failed argument evaluation cannot place a call. -/
example {ι : Operand} (ctx : Context) (st : State)
    (args : Args Ty.denote [.address, .u256, .bytes])
    (f : Failure) (failed : args.values ctx = .error f) :
    (Stmt.rawCall (ι := ι) args).Covered (fun _ _ _ _ _ => False) (fun _ _ => False) ctx st := by
  intro _ _ _ ok
  rw [failed] at ok
  cases ok

/-- Only the addressed counter's next method is needed. The second
request uses the state returned by a successful first call. In isolated
copies, substituting the caller's address for the counter or reusing the
original state for the second call broke `asker_covered`. -/
def CounterAgrees (ctx : Context) (W : State → Ir.Machine → Prop)
    (children : Ir.Children) (target : Address) (st : State) : Prop :=
  let next := Interacts W ctx children (.call ⟨target, 0, .method ICounter.next.sig []⟩)
  next st ∧ ∀ value after, callNext .all ctx ICounter.next.sig target 0 [] st = .ok (value, after) →
    next after

/-- The installed route needs only the counter selected by the caller.
A malformed request or refusal before entry needs no counter assumption. -/
theorem asker_covered {used : Slot.Footprint} {ctx : Context} {R : Models ctx.self}
    {children : Ir.Children} {data : ByteArray} {st : State}
    (counter : ∀ target, 4 ≤ data.size → ctx.callvalue = 0 →
      (asker.route (U256.ofBytes (data.extract 0 4))).isSome →
      Values.read [.address] data 4 = some (target, ()) →
      CounterAgrees {ctx with input := data} (Compile.Sim.World asker.layout used R) children target st) :
    asker.Covered used ctx R children data st := by
  constructor
  · intro _ r mem
    change none = some r at mem
    cases mem
  · intro long m routed paid args read
    have someRoute : (asker.route (U256.ofBytes (data.extract 0 4))).isSome := by
      rw [show asker.route _ = some m from routed]
      rfl
    have installed : m ∈ asking.module.methods := List.mem_of_find?_eq_some routed
    simp only [IAsker.Impl.Given.module, IAsker.Impl.Given.handlers, Interface.Handlers.module,
      Interface.Handlers.methods, List.mem_cons, List.not_mem_nil, or_false] at installed
    subst m
    obtain ⟨target, _⟩ := args
    have agree := counter target long (paid.resolve_left (by decide)) someRoute read
    constructor
    · intro to ht sent he vs hv
      cases ht
      cases he
      cases hv
      exact agree.1
    · intro value after ok
      constructor
      · intro to ht sent he vs hv
        cases ht
        cases he
        cases hv
        exact agree.2 value after ok
      · intro _ _ _
        trivial

/-- The two calls are covered by the compiled runtime theorem, conditional
on the selected counter's behaviour, including callbacks. -/
theorem asker_call_sound {share : Bool} {out : Compile.Compiled}
    (compiled : compile asker share = .ok out)
    {used : Slot.Footprint}
    (separates : Hash.Separates Compile.keccakWords used asker.layout) {ctx : Context} {st : State}
    {block : Evm.Block} {msg : Evm.Message} {world : Evm.World} (code : msg.code = out.runtime)
    (empty : ctx.immutables = [])
    (facts : Fits ctx block msg) {R : Models ctx.self}
    (represents : Represents asker used R st world)
    (small : msg.data.size < 2 ^ 64)
    (counter : ∀ target, 4 ≤ msg.data.size → ctx.callvalue = 0 →
      (asker.route (U256.ofBytes (msg.data.extract 0 4))).isSome →
      Values.read [.address] msg.data 4 = some (target, ()) →
      CounterAgrees {ctx with input := msg.data} (Compile.Sim.World asker.layout used R)
        (Compile.machineChildren block msg) target st)
    (fuel : Nat) :
    Ended world msg.static (Compile.CallLimit asker out block msg world)
      (Matches asker used R world (asker.call ctx msg.data st))
      (Evm.execute fuel block msg world) :=
  Compile.call_sound compiled separates (by rw [code, empty, wordBytes_nil, ByteArray.append_empty])
    ⟨(), empty⟩ facts represents small
    (asker_covered counter) fuel

/-! ## The locked vault

Share pricing uses 512-bit intermediates and divides by a word. The
external premise covers the token and callbacks. It does not assert
that an arbitrary token honours a transfer. -/

abbrev vault : Contract := Omegyu.Std.Vault.contract

/-- The compiled vault follows the source subject to the exhaustion,
memory and static-call outcomes allowed by `Ended`. -/
theorem vault_call_sound {share : Bool} {out : Compile.Compiled}
    (compiled : compile vault share = .ok out)
    {used : Slot.Footprint}
    (separates : Hash.Separates Compile.keccakWords used vault.layout) {ctx : Context} {st : State}
    {block : Evm.Block} {msg : Evm.Message} {world : Evm.World}
    (code : msg.code = out.runtime ++ wordBytes ctx.immutables)
    (bound : ∃ config, ctx.immutables = vault.ctorResult.encode config)
    (facts : Fits ctx block msg) {R : Models ctx.self}
    (represents : Represents vault used R st world)
    (small : msg.data.size < 2 ^ 64)
    (covered : vault.Covered used ctx R (Compile.machineChildren block msg) msg.data st)
    (fuel : Nat) :
    Ended world msg.static (Compile.CallLimit vault out block msg world)
      (Matches vault used R world (vault.call ctx msg.data st))
      (Evm.execute fuel block msg world) :=
  Compile.call_sound compiled separates code bound facts represents small covered fuel

/-- Deployment installs the compiled runtime and initializes the asset
as the source constructor specifies, subject to the same machine model. -/
theorem vault_deploy_sound {share : Bool} {out : Compile.Compiled}
    (compiled : compile vault share = .ok out) {used : Slot.Footprint}
    (separates : Hash.Separates Compile.keccakWords used vault.layout) {ctx : Context} {st : State}
    {block : Evm.Block} {msg : Evm.Message} {world : Evm.World} {args : ByteArray}
    (code : msg.code = out.creation ++ args) (facts : Fits ctx block msg) {R : Models ctx.self}
    (represents : Represents vault used R st world) (small : msg.code.size < 2 ^ 64)
    (noInput : msg.data = .empty)
    (covered : vault.CtorCovered used ctx R (Compile.machineChildren block msg) args st)
    (fuel : Nat) :
    Ended world msg.static (Compile.DeployLimit vault out block msg world)
      (Deployed vault used R world out.runtime (vault.deploy ctx args st))
      (Evm.execute fuel block msg world) :=
  Compile.deploy_sound compiled
    separates code facts represents small noInput covered fuel

/-! ## String storage across deployment and calls -/

abbrev founded : Contract := Tests.Abi.founded

/-- The runtime reads and replaces a string and uses string keys. -/
theorem founded_call_sound {share : Bool} {out : Compile.Compiled}
    (compiled : compile founded share = .ok out)
    {used : Slot.Footprint}
    (separates : Hash.Separates Compile.keccakWords used founded.layout) {ctx : Context} {st : State}
    {block : Evm.Block} {msg : Evm.Message} {world : Evm.World} (code : msg.code = out.runtime)
    (empty : ctx.immutables = [])
    (facts : Fits ctx block msg) {R : Models ctx.self}
    (represents : Represents founded used R st world)
    (small : msg.data.size < 2 ^ 64)
    (covered : founded.Covered used ctx R (Compile.machineChildren block msg) msg.data st)
    (fuel : Nat) :
    Ended world msg.static (Compile.CallLimit founded out block msg world)
      (Matches founded used R world (founded.call ctx msg.data st))
      (Evm.execute fuel block msg world) :=
  Compile.call_sound compiled separates (by rw [code, empty, wordBytes_nil, ByteArray.append_empty])
    ⟨(), empty⟩ facts represents small covered fuel

/-- The constructor stores a dynamic string and a score under a string key. -/
theorem founded_deploy_sound {share : Bool} {out : Compile.Compiled}
    (compiled : compile founded share = .ok out) {used : Slot.Footprint}
    (separates : Hash.Separates Compile.keccakWords used founded.layout) {ctx : Context} {st : State}
    {block : Evm.Block} {msg : Evm.Message} {world : Evm.World} {args : ByteArray}
    (code : msg.code = out.creation ++ args) (facts : Fits ctx block msg) {R : Models ctx.self}
    (represents : Represents founded used R st world) (small : msg.code.size < 2 ^ 64)
    (noInput : msg.data = .empty)
    (covered : founded.CtorCovered used ctx R (Compile.machineChildren block msg) args st)
    (fuel : Nat) :
    Ended world msg.static (Compile.DeployLimit founded out block msg world)
      (Deployed founded used R world out.runtime (founded.deploy ctx args st))
      (Evm.execute fuel block msg world) :=
  Compile.deploy_sound compiled
    separates code facts represents small noInput covered fuel

/-! ## Records, sums, arrays of arrays and keys with dynamic members -/

abbrev stored : Contract := Tests.Stored.contract

/-- Every installed method, including all reads and replacements of
whole dynamic values, uses the universal lowering theorem. -/
theorem stored_call_sound {share : Bool} {out : Compile.Compiled}
    (compiled : compile stored share = .ok out)
    {used : Slot.Footprint}
    (separates : Hash.Separates Compile.keccakWords used stored.layout) {ctx : Context} {st : State}
    {block : Evm.Block} {msg : Evm.Message} {world : Evm.World} (code : msg.code = out.runtime)
    (empty : ctx.immutables = [])
    (facts : Fits ctx block msg) {R : Models ctx.self}
    (represents : Represents stored used R st world)
    (small : msg.data.size < 2 ^ 64)
    (covered : stored.Covered used ctx R (Compile.machineChildren block msg) msg.data st)
    (fuel : Nat) :
    Ended world msg.static (Compile.CallLimit stored out block msg world)
      (Matches stored used R world (stored.call ctx msg.data st))
      (Evm.execute fuel block msg world) :=
  Compile.call_sound compiled separates (by rw [code, empty, wordBytes_nil, ByteArray.append_empty])
    ⟨(), empty⟩ facts represents small covered fuel

end Tests.EndToEnd
