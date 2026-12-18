import Omegyu.Compile.Law.Sound.Capacity

/-!
# The compiler is correct

`call_sound` relates runtime execution to `Contract.call`. Returns match
the bytes and represented state. Reverts restore the starting world and
either match the source failure data or have the exact capacity evidence
in `CallLimit` and `Ir.Demand.Exceeds`. The constructor theorem
`deploy_sound` does the same for `Contract.deploy`, linking the runtime
and encoded constructor result. See `Ended.revert` and `Ended.of_fits`.

For every contract, `runtime_lowered` and `creation_lowered` derive both
semantic agreement and protection of the emitter's memory cells through
either optimiser setting. The end theorems combine these proofs with the
emitter's checker, assembly optimisation and assembly (`emitted_ends`).

The execution premises are

* the hash separates the inputs the run hashes (`Hash.Separates` on `used`,
  `Contract.Covered`), the one assumption on Keccak-256, including avoidance of
  the layout's occupied ranges;
* for calls, the code ends in the executing implementation's encoded
  constructor result (`typed`), provided by `deployed_image` on deployment;
* the block and the message carry the context's facts (`Fits`), and the
  world represents the state (`Represents`);
* the call data is shorter than `2 ^ 64` bytes, and so is the creation code
  with the constructor's arguments;
* for each external request the source reaches, `Contract.Covered`
  or `Contract.CtorCovered` requires the oracle to agree with the
  actual callee from related states (`Sim.Interacts`). This covers
  effects of callbacks, refusal of methods without code, preservation by
  view calls, the size of typed replies and the effects of delegation.
  For a reached creation, `Sim.Creates` includes the returned address
  and the resumed state even when the address is zero. The machine
  itself supplies `Emit.CallsAgree`.

Interpreter exhaustion and the refusal of a forbidden static effect
remain separate outcomes. Neither can justify a revert with arbitrary
bytes. The capacity controls are recorded in `Sound/Capacity.lean`.

Replayed on isolated copies of `Compile/Contract.lean` on 2026-12-14.
The unchecked emitter returned its usual certificate without running
`Check.verdict`. Each unchanged control passed.

| Mutation | Rejected at |
|---|---|
| `compile` uses the unchecked emission | `compile_inv` |
| `assembled` skips the check of `assembleChecked` | `emitted_ends` |
| the creation code is emitted for a runtime code one byte longer | `compile_inv` |
| the creation code omits the runtime code | `compile_inv` |
| `lowered` reports no scratch memory | `lowered_inv` |

On copies of the end theorems, giving `call_sound` creation code or
`deploy_sound` runtime code followed by arguments broke the corresponding
proof. Both unmodified statements checked. Disabling the duplicate-selector
check in `runtime` broke `compiled_distinct` with a passing control.
-/

namespace Omegyu.Compile

variable {backend : Target}

open Omegyu.Evm (Block Message execute)

/-- A successful compilation discharges the selector collision premise
of `Contract.call_method` for every installed method. -/
theorem compiled_distinct {C : Contract} {share : Bool} {out : Compiled backend}
    (compiled : compile C share backend = .ok out) {sig : Sig}
    (installed : sig ∈ C.methods.map Method.sig) :
    ∀ other ∈ C.methods, other.selector = selector sig.name sig.params → sig.reaches other := by
  obtain ⟨m, belongs, rfl⟩ := List.mem_map.mp installed
  obtain ⟨⟨_, _, _, _, lowered, _, _⟩, _⟩ := compile_inv compiled
  obtain ⟨raw, g, ran, _, _⟩ := lowered_inv lowered
  have unique : (C.methods.map Method.selector).Nodup := by
    unfold runtime at ran
    dsimp only at ran
    split at ran
    · cases ran
    · rename_i whole
      exact Sim.nodup_of_eraseDups _ (by simpa using whole)
  intro other mem eq
  change other.selector = m.selector at eq
  have same : other = m := by
    generalize C.methods = ms at belongs mem unique
    induction ms with
    | nil => cases mem
    | cons head rest ih =>
      obtain ⟨apart, tail⟩ := List.nodup_cons.mp unique
      rcases List.mem_cons.mp belongs with rfl | inside <;>
        rcases List.mem_cons.mp mem with rfl | found
      · rfl
      · exact False.elim (apart (List.mem_map.mpr ⟨_, found, eq⟩))
      · exact False.elim (apart (List.mem_map.mpr ⟨_, inside, eq.symm⟩))
      · exact ih inside found tail
  simp [same, Method.sig, Sig.reaches]

/-- How the machine's run of a call or deployment ends. -/
local notation "Result" => Omegyu.Evm.Result

/-- The machine's end of a call against the source's: the bytes the source
returns and a world that represents its state after, or the data of its
failure reverted and the world as it was. -/
def Matches (C : Contract) (used : Slot.Footprint) {owner : Address}
    (R : Sim.Models owner) (start : Evm.World) :
    Except Failure (ByteArray × State) → Result → Prop
  | .ok (out, st), ⟨.returned data, w⟩ => data = out ∧ Represents C used R st w
  | .error f, ⟨.reverted data, w⟩ => data = f.data ∧ w = start
  | _, _ => False

/-- The machine's end of a deployment against the source's: the runtime
code returned and a world that represents the state after, or the data of
the failure reverted and the world as it was. -/
def Deployed (C : Contract) (used : Slot.Footprint) {owner : Address}
    (R : Sim.Models owner) (start : Evm.World)
    (runtime : ByteArray) : Except Failure State → Result → Prop
  | .ok st, ⟨.returned data, w⟩ =>
    data = runtime ++ wordBytes st.immutables ∧ Represents C used R st w
  | .error f, ⟨.reverted data, w⟩ => data = f.data ∧ w = start
  | _, _ => False

/-- A successful source deployment supplies a result of the constructor's
declared type. Its complete runtime fits the deployment limit and has an
allowed first byte. Dropping the result from `Contract.finish` or testing
the first byte with the result prepended broke the proof in isolation.
The unchanged controls passed. -/
theorem deployed_image {C : Contract} {share : Bool} {out : Compiled backend}
    (compiled : compile C share backend = .ok out) {ctx : Context} {args : ByteArray} {st after : State}
    (deployed : C.deploy ctx args st = .ok after) :
    (∃ v : C.ctorResult.denote, after.immutables = C.ctorResult.encode v) ∧
      (out.runtime ++ wordBytes after.immutables).size ≤ 24576 ∧
      (out.runtime ++ wordBytes after.immutables).data[0]? ≠ some 0xef := by
  obtain ⟨-, _, _, _, _, _, _, _, _, _, fits⟩ := compile_inv compiled
  simp only [Contract.deploy, bind, Except.bind, pure, Except.pure] at deployed
  split at deployed
  · cases deployed
  split at deployed
  case h_2 => cases deployed
  split at deployed
  · cases deployed
  rename_i pair _
  cases deployed
  refine ⟨⟨pair.1, rfl⟩, ?_, ?_⟩
  · simp only [Contract.finish, ByteArray.size_append, size_wordBytes,
      Ty.length_encode C.ctorResult pair.1 C.fixed]
    exact fits
  · exact out.ordinary _

/-- A compiler-generated allocation panic needs the exact failed request
of this invocation and proof of overflow. Ordinary source reverts,
including an explicit 0x41, go through `holds`. -/
def Ended (start : Evm.World) (static : Bool) (reached : Ir.Demand → Prop)
    (holds : Result → Prop) (r : Result) : Prop :=
  r.outcome.exhausted = true ∨
    (r.outcome = .reverted (Ir.panicData 0x41) ∧ r.world = start ∧
      ∃ d, reached d ∧ d.Exceeds) ∨
    (static = true ∧ (r.outcome = .failed .staticWrite ∨ r.outcome = .failed .staticValue) ∧
      r.world = start) ∨
    holds r

/-- A revert must match the source or roll back on a proved capacity
failure. This applies even in a static frame and needs no fuel premise. -/
theorem Ended.revert {start : Evm.World} {static : Bool} {reached : Ir.Demand → Prop}
    {holds : Result → Prop} {r : Result} {data : ByteArray}
    (sound : Ended start static reached holds r) (reverted : r.outcome = .reverted data) :
    holds r ∨ (data = Ir.panicData 0x41 ∧ r.world = start ∧ ∃ d, reached d ∧ d.Exceeds) := by
  rcases sound with exhausted | ⟨panic, rest⟩ | ⟨_, refused | refused, _⟩ | matched
  · rw [reverted] at exhausted
    cases exhausted
  · exact .inr ⟨Evm.Outcome.reverted.inj (reverted.symm.trans panic), rest⟩
  · cases reverted.symm.trans refused
  · cases reverted.symm.trans refused
  · exact .inl matched

/-- In a non-static frame with sufficient execution resources and room
for the requests of this invocation, the byte result matches the source. -/
theorem Ended.of_fits {start : Evm.World} {reached : Ir.Demand → Prop}
    {holds : Result → Prop} {r : Result}
    (sound : Ended start false reached holds r) (runs : r.outcome.exhausted = false)
    (fits : ∀ d, reached d → ¬d.Exceeds) : holds r := by
  rcases sound with exhausted | ⟨_, _, d, here, over⟩ | ⟨static, _⟩ | matched
  · cases runs.symm.trans exhausted
  · exact False.elim (fits d here over)
  · cases static
  · exact matched

/-- Transfer a capacity failure only with its reached operands. -/
theorem ended {self : Address} {static : Bool} {start : Evm.World} {deployed : ByteArray}
    {o : Ir.Outcome} {r : Result} {β : Type} {ok : Ir.Outcome → β → State → Prop}
    {src : Except Failure (β × State)} {holds : Result → Prop} {reached : Ir.Demand → Prop}
    (ends : Emit.Ends self static start deployed o r) (final : Sim.Final ok o src)
    (record : ∀ d, o = .limited d → reached d)
    (bridge : Emit.Agrees self start deployed o r → Sim.Ends ok o src → holds r) :
    Ended start static reached holds r := by
  rcases ends with ex | agrees | refused
  · exact .inl ex
  · rcases final with over | e
    · cases o with
      | limited d =>
        obtain ⟨outcome, w⟩ := r
        cases outcome with
        | reverted data =>
          obtain ⟨same, rfl⟩ := agrees
          exact .inr (.inl ⟨by rw [same], rfl, d, record d rfl, over⟩)
        | _ => exact agrees.elim
      | _ => exact False.elim over
    · exact .inr (.inr (.inr (bridge agrees e)))
  · exact .inr (.inr (.inl refused))

/-- A call ends as the source's does. -/
theorem matches_call {C : Contract} {used : Slot.Footprint} {self owner : Address}
    {R : Sim.Models owner} (addr : self = owner) {start : Evm.World} {deployed : ByteArray}
    {o : Ir.Outcome} {r : Result} {src : Except Failure (ByteArray × State)}
    (agrees : Emit.Agrees self start deployed o r)
    (e : Sim.Ends (fun o out st => match o with
      | .returned data m => data = out ∧ Sim.World C.layout used R st m
      | _ => False) o src) :
    Matches C used R start src r := by
  subst self
  obtain ⟨outcome, w⟩ := r
  cases src with
  | ok p =>
    obtain ⟨out, st⟩ := p
    cases o with
    | returned data m =>
      obtain ⟨rfl, state⟩ := e
      cases outcome with
      | returned data' =>
        obtain ⟨rfl, mir⟩ := agrees
        exact ⟨rfl, m, state, mir⟩
      | reverted _ => exact agrees.elim
      | failed _ => exact agrees.elim
    | _ => exact e.elim
  | error f =>
    cases o with
    | reverted data =>
      cases outcome with
      | reverted data' =>
        obtain ⟨rfl, rfl⟩ := agrees
        exact ⟨e, rfl⟩
      | returned _ => exact agrees.elim
      | failed _ => exact agrees.elim
    | _ => exact e.elim

/-- A deployment ends as the source's does. -/
theorem matches_deploy {C : Contract} {used : Slot.Footprint} {self owner : Address}
    {R : Sim.Models owner} (addr : self = owner) {start : Evm.World} {runtime : ByteArray}
    {o : Ir.Outcome} {r : Result} {src : Except Failure State}
    (agrees : Emit.Agrees self start runtime o r)
    (e : Sim.Ends (Sim.Installed runtime (Sim.World C.layout used R)) o
      (src.map fun st => ((), st))) :
    Deployed C used R start runtime src r := by
  subst self
  obtain ⟨outcome, w⟩ := r
  cases src with
  | ok st =>
    cases o with
    | deployed m =>
      cases outcome with
      | returned data' =>
        obtain ⟨rfl, mir⟩ := agrees
        exact ⟨by rw [e.1, wordBytes_nil, ByteArray.append_empty], m, e.2, mir⟩
      | reverted _ => exact agrees.elim
      | failed _ => exact agrees.elim
    | returned data m =>
      cases outcome with
      | returned data' =>
        obtain ⟨rfl, mir⟩ := agrees
        exact ⟨e.1, m, e.2, mir⟩
      | reverted _ => exact agrees.elim
      | failed _ => exact agrees.elim
    | _ => exact e.elim
  | error f =>
    cases o with
    | reverted data =>
      cases outcome with
      | reverted data' =>
        obtain ⟨rfl, rfl⟩ := agrees
        exact ⟨e, rfl⟩
      | returned _ => exact agrees.elim
      | failed _ => exact agrees.elim
    | _ => exact e.elim

/-- Runtime execution in any loaded frame, including a callback. Capacity
failures carry the same depth as the executing machine. -/
theorem frame_sound (depth : Nat) {C : Contract} {share : Bool} {out : Compiled backend}
    (compiled : compile C share backend = .ok out) {used : Slot.Footprint}
    (separates : Hash.Separates keccakWords used C.layout) {ctx : Context} {st : State}
    {block : Block} {msg : Message} {world : Evm.World}
    (code : msg.code = out.runtime ++ wordBytes ctx.immutables)
    (typed : ∃ v : C.ctorResult.denote, ctx.immutables = C.ctorResult.encode v)
    (facts : Fits ctx block msg) {R : Sim.Models ctx.self}
    (represents : Represents C used R st world)
    (small : msg.data.size < 2 ^ 64)
    (covered : C.Covered used ctx R (machineChildren block msg depth) msg.data st)
    (fuel : Nat) (limits : Evm.Limits := .machine) :
    Ended world msg.static (CallLimit C out block msg world)
      (Matches C used R world (C.call ctx msg.data st))
      (Evm.Frame.run limits fuel depth world (.enter block msg world)) := by
  obtain ⟨m, state, mir⟩ := represents
  rw [← facts.self] at mir
  let children := machineChildren block msg depth
  have empty := empty_machineCall block msg depth
  obtain ⟨⟨program, scratch, emitted, cert, hl, he, ha⟩, -⟩ := compile_inv compiled
  obtain ⟨above, room, low⟩ := emittedChecked_heap he
  have heap : scratch ≤ cert.heapBase := by omega
  obtain ⟨-, size, -⟩ := emittedChecked_inv he
  obtain ⟨value, encoded⟩ := typed
  have short : out.runtime.size < 2 ^ 256 := by
    obtain ⟨-, _, _, _, _, _, _, _, _, _, fits⟩ := compile_inv compiled
    omega
  obtain ⟨agrees, avoidsAll⟩ := runtime_lowered C hl
    (c := irContext block msg (out.runtime.size + cert.runtimeSize) children)
    (entry_assumes (children := children) (st := st) (m := m) separates facts empty state heap low)
    ⟨C.fixed, by change out.runtime.size + cert.runtimeSize < _; omega,
      value, out.runtime, encoded, code, by change out.runtime.size + cert.runtimeSize = _; omega⟩
    small covered
  have ends := emitted_frame (depth := depth) he ha code
    (entry_start (codeEnd := out.runtime.size) children mir)
    (fun _ => Emit.calling_machineCall block msg depth rfl rfl)
    (avoidsAll _ above (Nat.le_refl _)) fuel limits
  exact ended ends agrees
    (fun d hit => ⟨share, compiled, depth, reached hl he ha mir d hit⟩) (matches_call facts.self)

/-- The runtime code of a compiled contract runs a call on the machine as
the contract does, or exhausts, from a world that represents the state. -/
theorem call_sound {C : Contract} {share : Bool} {out : Compiled backend}
    (compiled : compile C share backend = .ok out) {used : Slot.Footprint}
    (separates : Hash.Separates keccakWords used C.layout) {ctx : Context} {st : State}
    {block : Block} {msg : Message} {world : Evm.World}
    (code : msg.code = out.runtime ++ wordBytes ctx.immutables)
    (typed : ∃ v : C.ctorResult.denote, ctx.immutables = C.ctorResult.encode v)
    (facts : Fits ctx block msg) {R : Sim.Models ctx.self}
    (represents : Represents C used R st world)
    (small : msg.data.size < 2 ^ 64)
    (covered : C.Covered used ctx R (machineChildren block msg) msg.data st)
    (fuel : Nat) (limits : Evm.Limits := .machine) :
    Ended world msg.static (CallLimit C out block msg world)
      (Matches C used R world (C.call ctx msg.data st))
      (execute fuel block msg world limits) := by
  have nonempty : msg.code.size ≠ 0 := by
    rw [code, ByteArray.size_append]
    have := out.nonempty
    omega
  rw [execute, ite_eq_right nonempty]
  exact frame_sound 0 compiled separates code typed facts represents small covered fuel limits

/-- The creation code of a compiled contract, followed by the constructor's
arguments, deploys it on the machine as `Contract.deploy` says, returning
the runtime code, or exhausts, from a world that represents the state. -/
theorem link_sound {C : Contract} {image : ByteArray} {share : Bool} {out : Compiled backend}
    (compiled : link C image share backend = .ok out) {used : Slot.Footprint}
    (separates : Hash.Separates keccakWords used C.layout) {ctx : Context} {st : State}
    {block : Block} {msg : Message} {world : Evm.World} {args : ByteArray}
    (code : msg.code = out.creation ++ args) (facts : Fits ctx block msg) {R : Sim.Models ctx.self}
    (represents : Represents C used R st world) (small : msg.code.size < 2 ^ 64)
    (noInput : msg.data = .empty)
    (covered : C.CtorCovered used ctx R (machineChildren block msg) args st)
    (fuel : Nat) (limits : Evm.Limits := .machine) :
    Ended world msg.static (DeployLimit C out block msg world)
      (Deployed C used R world out.runtime (C.deploy ctx args st))
      (execute fuel block msg world limits) := by
  obtain ⟨m, state, mir⟩ := represents
  rw [← facts.self] at mir
  let children := machineChildren block msg
  have empty := empty_machineCall block msg
  obtain ⟨same, program, scratch, emitted, cert, ctor, hl, he, ha, creation, -⟩ := link_inv compiled
  obtain ⟨above, room, low⟩ := emittedChecked_heap he
  obtain ⟨-, size, -⟩ := emittedChecked_inv he
  have heap : scratch ≤ cert.heapBase := by omega
  have laid : msg.code = ctor ++ out.runtime ++ args := by rw [code, creation]
  have short : ctor.size < 2 ^ 256 := by
    have back := (assembled_ok ha).1
    unfold Evm.decodesBack at back
    simp only [Bool.and_eq_true, decide_eq_true_eq] at back
    exact back.1
  have nonempty : msg.code.size ≠ 0 := by
    rw [laid, ByteArray.size_append, ByteArray.size_append]
    have := out.nonempty
    omega
  have codeEnd : msg.code.extract (ctor.size + cert.runtimeSize) msg.code.size = args := by
    rw [size, ← ByteArray.size_append, laid]
    exact extract_after _ _
  obtain ⟨deploys, avoidsAll⟩ := creation_lowered C (image := out.runtime) hl
    (c := irContext block msg (ctor.size + cert.runtimeSize) children)
    (entry_assumes (children := children) (st := st) (m := m) separates facts empty state heap low)
    ⟨noInput, ctor, args, laid, by rw [size]; rfl⟩ small (by
      intro pays values read
      exact covered pays values (by rw [← codeEnd]; exact read))
  have args' : Sim.ctorArgs (irContext block msg (ctor.size + cert.runtimeSize) children) = args :=
    codeEnd
  rw [args'] at deploys
  have ends := emitted_ends he ha (rest := out.runtime ++ args)
    (by rw [laid, ByteArray.append_assoc]) nonempty
    (entry_start (codeEnd := ctor.size) children mir)
    (fun _ => Emit.calling_machineCall block msg 0 rfl rfl)
    (avoidsAll _ above (Nat.le_refl _)) fuel limits
  rw [deployed_eq laid size short] at ends
  subst image
  exact ended ends deploys
    (fun d hit => ⟨share, ctor, compiled, creation, reached hl he ha mir d hit⟩)
    (matches_deploy facts.self)

/-- The creation code of a compiled contract, followed by the constructor's
arguments, deploys it on the machine as `Contract.deploy` says, returning
the runtime code, or exhausts, from a world that represents the state. -/
theorem deploy_sound {C : Contract} {share : Bool} {out : Compiled backend}
    (compiled : compile C share backend = .ok out) {used : Slot.Footprint}
    (separates : Hash.Separates keccakWords used C.layout) {ctx : Context} {st : State}
    {block : Block} {msg : Message} {world : Evm.World} {args : ByteArray}
    (code : msg.code = out.creation ++ args) (facts : Fits ctx block msg) {R : Sim.Models ctx.self}
    (represents : Represents C used R st world) (small : msg.code.size < 2 ^ 64)
    (noInput : msg.data = .empty)
    (covered : C.CtorCovered used ctx R (machineChildren block msg) args st)
    (fuel : Nat) (limits : Evm.Limits := .machine) :
    Ended world msg.static (DeployLimit C out block msg world)
      (Deployed C used R world out.runtime (C.deploy ctx args st))
      (execute fuel block msg world limits) := by
  exact link_sound (compiled_link compiled) separates code facts represents small noInput covered fuel limits

end Omegyu.Compile
