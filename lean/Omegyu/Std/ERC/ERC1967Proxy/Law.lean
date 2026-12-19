import Omegyu.Std.ERC.ERC1967Proxy
import Omegyu.Logic.Derive
import Omegyu.Compile.Law.Sound
import Omegyu.Ir.Law.Memory.Bytes

/-!
# Deployment and forwarding

The delegate runs in the proxy's account. Only an implementation trusted
by the owner can give meaning to that account's application storage.
The machine result covers exhaustion, static violations and memory limits
as in the compiler's Ended predicate.

In isolated runs with passing controls, replacing delegation with a call,
reading transient storage, shifting the input or returning success on
failure broke `forward`, used by `runtime_sound`. Linking a constant image
broke `compiled`, required by both machine laws. Moving the slot broke
`position` and reversing the empty-input test broke `empty_init`. Reversing
the code, payment or post-migration checks, logging self or delegating to
self broke `installed`. Initializing self broke `initialized`.
-/

namespace Omegyu.Std.ERC1967Proxy

open Compile

/-- The implementation is selected in the proxy's account at call time. -/
def implementation (m : Ir.Machine) : Address :=
  (m.storage (BitVec.ofNat 256 slot)).setWidth 160

def forwarded (c : Ir.Context) (m : Ir.Machine) : Ir.Answer :=
  c.call ⟨.delegate, .all⟩ (implementation m) 0 c.calldata
    {m with memory := m.memory.write buffer c.calldata}

def FitsReply : Ir.Answer → Prop
  | .returned data _ => data.size < 2 ^ 256
  | .reverted _ => True

/-- The entire result must cross the boundary. Caller memory is private
to the frame. All storage, balance, code and log observations survive. -/
def Forwards (a : Address) : Ir.Answer → Ir.Outcome → Prop
  | .returned data after, .returned out post =>
      out = data ∧ ∀ w, Emit.Mirrors a post w → Emit.Mirrors a after w
  | .reverted data, .reverted out => out = data
  | _, _ => False

private theorem full (data : ByteArray) : Ir.padded data 0 data.size = data := by
  rw [Sim.padded_prefix _ _ _ (by omega), ByteArray.extract_zero_size, ByteArray.extract_zero_size]

theorem forward (c : Ir.Context) (m : Ir.Machine)
    (safe : ∀ cells, c.cells = some cells → cells.hi ≤ buffer)
    (small : c.calldata.size < 2 ^ 256)
    (fits : FitsReply (forwarded c m)) :
    Forwards c.address (forwarded c m) (runtime.run c {} m) := by
  have clear : ∀ n, Ir.Cells.hit c.cells buffer n = false := fun _ => Sim.hit_above safe
  have ptr : (BitVec.ofNat 256 buffer).toNat = buffer := rfl
  have size : (BitVec.ofNat 256 c.calldata.size).toNat = c.calldata.size :=
    Nat.mod_eq_of_lt small
  have zero : (0 : U256).toNat = 0 := rfl
  simp only [runtime, Ir.Code.run, Ir.Expr.eval, Ir.Env.eval, Ir.Vars.set, size, ptr, clear,
    ↓reduceIte, Bool.false_eq_true, zero, full, Ir.Memory.read_write_self,
    Ir.Machine.called, Ir.CallKind.noTransfer]
  unfold forwarded implementation at fits ⊢
  split
  · rename_i out after eq
    rw [eq] at fits ⊢
    have bounded : (BitVec.ofNat 256 out.size).toNat = out.size := Nat.mod_eq_of_lt fits
    simp only [Ir.ofBool, ↓reduceIte, bounded, Nat.zero_add, gt_iff_lt, Nat.lt_irrefl,
      full, Ir.Memory.read_write_self]
    refine ⟨rfl, fun w mir => ?_⟩
    exact Emit.Check.Mirrors.remachine mir rfl rfl rfl rfl rfl
  · rename_i out eq
    rw [eq]
    rfl

def Matches (a : Address) (start : Evm.World) : Ir.Answer → Evm.Result → Prop
  | .returned data after, ⟨.returned out, w⟩ => out = data ∧ Emit.Mirrors a after w
  | .reverted data, ⟨.reverted out, w⟩ => out = data ∧ w = start
  | _, _ => False

private theorem matches_result {a : Address} {start : Evm.World} {answer : Ir.Answer}
    {o : Ir.Outcome} {r : Evm.Result} {image : ByteArray}
    (f : Forwards a answer o) (endRun : Emit.Agrees a start image o r) :
    Matches a start answer r := by
  obtain ⟨out, w⟩ := r
  cases answer <;> cases o <;> try contradiction
  · cases out <;> try contradiction
    exact ⟨endRun.1.trans f.1, f.2 w endRun.2⟩
  · cases out <;> try contradiction
    exact ⟨endRun.1.trans f, endRun.2⟩

theorem compiled {out : Compile.Compiled} (built : compile = .ok out) :
    Compile.link bootstrap out.runtime = .ok out ∧
    ∃ asm cert, Emit.emittedChecked runtime 0 = .ok (asm, cert) ∧
      Compile.assembled asm = .ok out.runtime ∧ cert.heapBase ≤ buffer := by
  unfold compile at built
  obtain ⟨prefixCode, he, linked⟩ := Emit.Check.bind_eq_ok built
  have same := (link_inv linked).1
  rw [same]
  unfold image at he
  obtain ⟨⟨asm, cert⟩, emit, check⟩ := Emit.Check.bind_eq_ok he
  dsimp only at check
  split at check
  · cases check
  exact ⟨linked, asm, cert, emit, check, Nat.le_of_not_lt (by assumption)⟩

noncomputable def delegation (block : Evm.Block) (msg : Evm.Message) (w : Evm.World)
    (m : Ir.Machine) : Ir.Answer :=
  Emit.machineCall block msg 0 ⟨.delegate, .all⟩
    ((w.sload msg.self (BitVec.ofNat 256 slot)).setWidth 160) 0 msg.data m

theorem runtime_sound {out : Compile.Compiled} (built : compile = .ok out)
    {block : Evm.Block} {msg : Evm.Message} {w : Evm.World} {m : Ir.Machine}
    (code : msg.code = out.runtime) (world : Emit.Mirrors msg.self m w)
    (small : msg.data.size < 2 ^ 256)
    (fits : ∀ m, Emit.Mirrors msg.self m w → FitsReply (delegation block msg w m))
    (fuel : Nat) :
    Compile.Ended w msg.static (fun _ => False) (fun result => ∃ m, Emit.Mirrors msg.self m w ∧
      Matches msg.self w (delegation block msg w m) result)
      (Evm.execute fuel block msg w) := by
  obtain ⟨_, asm, cert, he, ha, room⟩ := compiled built
  let ctx := irContext block msg (out.runtime.size + cert.runtimeSize) (machineChildren block msg)
  let start := entryMachine m cert.heapBase
  let paid := { start with memory := start.memory.write buffer msg.data }
  have mir : Emit.Mirrors msg.self paid w :=
    Emit.Check.Mirrors.remachine (m := m) world rfl rfl rfl rfl rfl
  have same : forwarded ctx start = delegation block msg w paid := by
    unfold delegation
    rw [Emit.Mirrors.storage world]
    rfl
  have ok : FitsReply (forwarded ctx start) := same.symm ▸ fits paid mir
  have safe : Ir.Avoids ⟨cert.frame, cert.heapBase⟩ ctx runtime start := by
    have f := forward {ctx with cells := some ⟨cert.frame, cert.heapBase⟩} start
      (fun _ h => by cases h; exact room) small ok
    intro touch
    rw [touch] at f
    exact (show ∀ a, ¬Forwards msg.self a .touched by intro a; cases a <;> intro h <;> cases h) _ f
  have ends := emitted_ends he ha (rest := .empty)
    (by rw [code, ByteArray.append_empty]) (by rw [code]; exact out.nonempty)
    (entry_start (codeEnd := out.runtime.size) (machineChildren block msg) world)
    (fun _ => Emit.calling_machineCall block msg 0 rfl rfl) safe fuel
  rcases ends with exhausted | agree | refused
  · exact .inl exhausted
  · refine .inr (.inr (.inr ⟨paid, mir, ?_⟩))
    rw [← same]
    exact matches_result (forward ctx start (by intro _ h; cases h) small ok) agree
  · exact .inr (.inr (.inl refused))

def active (s : State) : Address := s.get Slots.Roots.implementation.place

def upgraded (s : State) (target : Address) : State :=
  (s.set Slots.Roots.implementation.place target).log
    ⟨IERC1967.Event.Upgraded.decl, (target, ())⟩

/-- Installation must be observable by the delegated initializer. -/
def migrated (c : Context) (s : State) (target : Address) (data : Bytes) :
    Except Failure State :=
  c.oracle.delegate c.toEnv target data ((upgraded s target).record (.delegate target data))

variable {ι : Operand} (c : Context) (s : State) (target : Address) (data : Bytes)

theorem position : bootstrap.layout.base? Slots.Roots.implementation.decl = some slot ∧
    (BitVec.ofNat 256 slot : U256) =
      U256.ofBytes (Keccak.hash "eip1967.proxy.implementation".toUTF8) - 1 := by
  exact ⟨rfl, by decide +kernel⟩

theorem empty_init :
    (Fn.apply bootstrap.ctor (target, [], ())).run c s =
      .error (.error Error.ERC1967ProxyUninitialized.decl []) := by
  change (init (.var target) (.var [])).toUnit.run c s = _
  simp [init, Expr.length, evm_simp]; rfl

theorem installed (post : State) (small : data.length < 2 ^ 256)
    (ok : (install (ι := ι) (.var target) (.var data)).toUnit.run c s = .ok ((), post)) :
    c.oracle.hasCode target (s.account c.self target) ∧ active post = target ∧
    ((data = [] ∧ c.callvalue = 0 ∧ post = upgraded s target) ∨
      (data ≠ [] ∧ migrated c s target data = .ok post)) := by
  by_cases empty : data = []
  · subst data
    simp [install, hasCode, Expr.length, evm_simp, BitVec.lt_def] at ok
    obtain ⟨zero, live, rfl⟩ := ok
    exact ⟨live, by simp [active, evm_simp], .inl ⟨rfl, zero, rfl⟩⟩
  · have pos : 0#256 < BitVec.ofNat 256 data.length := by
      simp [BitVec.lt_def, Nat.mod_eq_of_lt small, List.length_pos_iff, empty]
    simp only [install, hasCode, Expr.length, evm_simp, pos, decide_true, ↓reduceIte] at ok
    cases h : migrated c s target data with
    | error e =>
      simp only [migrated, upgraded, evm_simp] at h
      simp [h, evm_simp] at ok
    | ok out =>
      simp only [migrated, upgraded, evm_simp] at h
      simp [h, evm_simp] at ok
      obtain ⟨live, same, rfl⟩ := ok
      exact ⟨live, same, .inr ⟨empty, rfl⟩⟩

theorem initialized (post : State) (small : data.length < 2 ^ 256)
    (ok : (Fn.apply bootstrap.ctor (target, data, ())).run c s = .ok ((), post)) :
    data ≠ [] ∧ c.oracle.hasCode target (s.account c.self target) ∧
      migrated c s target data = .ok post ∧ active post = target := by
  by_cases empty : data = []
  · subst data
    rw [empty_init] at ok
    contradiction
  have pos : 0#256 < BitVec.ofNat 256 data.length := by
    simp [BitVec.lt_def, Nat.mod_eq_of_lt small, List.length_pos_iff, empty]
  change (init (.var target) (.var data)).toUnit.run c s = _ at ok
  simp only [init, Expr.length, evm_simp, pos, decide_true, ↓reduceIte] at ok
  obtain ⟨live, same, rest⟩ := installed c s target data post small ok
  exact ⟨empty, live, (rest.resolve_left fun h => empty h.1).2, same⟩

theorem deploy_sound {out : Compile.Compiled} (built : compile = .ok out)
    {used : Slot.Footprint}
    (separates : Hash.Separates keccakWords used bootstrap.layout) {ctx : Context} {st : State}
    {block : Evm.Block} {msg : Evm.Message} {world : Evm.World} {args : ByteArray}
    (code : msg.code = out.creation ++ args) (facts : Fits ctx block msg) {R : Sim.Models ctx.self}
    (represents : Represents bootstrap used R st world) (small : msg.code.size < 2 ^ 64)
    (noInput : msg.data = .empty)
    (covered : bootstrap.CtorCovered used ctx R (machineChildren block msg) args st)
    (fuel : Nat) :
    Ended world msg.static (DeployLimit bootstrap out block msg world)
      (Deployed bootstrap used R world out.runtime (bootstrap.deploy ctx args st))
      (Evm.execute fuel block msg world) :=
  link_sound (compiled built).1 separates code facts represents small noInput covered fuel

end Omegyu.Std.ERC1967Proxy
