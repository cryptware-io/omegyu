import Omegyu.Compile.Emit.Law.Control
import Omegyu.Compile.Emit.Law.Effect
import Omegyu.Compile.Emit.Law.Load
import Omegyu.Compile.Emit.Law.Store
import Omegyu.Compile.Emit.Law.Copy
import Omegyu.Compile.Emit.Law.Alloc
import Omegyu.Compile.Emit.Law.Log
import Omegyu.Compile.Emit.Law.Account
import Omegyu.Compile.Emit.Law.Call
import Omegyu.Compile.Emit.Law.Create
import Omegyu.Compile.Emit.Law.End
import Omegyu.Compile.Emit.Law.Halt
import Omegyu.Compile.Emit.Law.Join
import Omegyu.Compile.Emit.Law.Proc
import Omegyu.Compile.Emit.Law.Invoke
import Omegyu.Compile.Emit.Law.Loop
import Omegyu.Compile.Emit.Law.Verdict
import Omegyu.Ir.Law.Avoids

/-!
# The checker's theorem

`walk_sound`: a walk that succeeds is sound (`WalkOk`), by induction on the
code, one case lemma for each form of code.  `check_sound`: code that the
checker accepts runs as its intermediate code (`Sound`).  The walk of the
whole program starts from an empty stack and a table whose one node is the
counter and the heap, both zero; the frame starts at the first atom with
empty memory, nothing returned and the world of the call.  Run with the
emitter's cells guarded, the intermediate code ends as it does unguarded,
because it leaves them alone (`Ir.Avoids.run_eq`).

`emittedChecked_sound`: the code `emittedChecked` returns is `Sound`.
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

namespace Setting

/-- What is asked of code with two parts is asked of the first. -/
theorem calls_left {a b : Bool} {X : Prop} (h : (a || b) = true → X) : a = true → X :=
  fun ha => h (by simp [ha])

/-- What is asked of code with two parts is asked of the second. -/
theorem calls_right {a b : Bool} {X : Prop} (h : (a || b) = true → X) : b = true → X :=
  fun hb => h (by simp [hb])

/-- A walk that succeeds is sound, by induction on the code, given that
calls end as the context says if the code makes any. -/
theorem walk_sound {E : Setting} (ok : E.Ok) :
    ∀ (code : Ir.Code), (code.calls = true → CallsAgree E.c E.block E.msg E.depth) →
      ∀ (ctx : Ctx) (S : Sym) (recs : List Record),
        walk E.prog ctx code S = .ok recs → E.WalkOk ctx code S recs
  | .let_ _ _ rest, k, ctx, _, _, h => walk_let ok (walk_sound ok rest k ctx) h
  | .sload _ _ _ rest, k, ctx, _, _, h => walk_sload ok (walk_sound ok rest k ctx) h
  | .sstore _ _ _ rest, k, ctx, _, _, h => walk_sstore ok (walk_sound ok rest k ctx) h
  | .mload _ _ rest, k, ctx, _, _, h => walk_mload ok (walk_sound ok rest k ctx) h
  | .mstore _ _ rest, k, ctx, _, _, h => walk_mstore ok (walk_sound ok rest k ctx) h
  | .mstore8 _ _ rest, k, ctx, _, _, h => walk_mstore8 ok (walk_sound ok rest k ctx) h
  | .mcopy _ _ _ rest, k, ctx, _, _, h => walk_mcopy ok (walk_sound ok rest k ctx) h
  | .calldatacopy _ _ _ rest, k, ctx, _, _, h =>
    walk_calldatacopy ok (walk_sound ok rest k ctx) h
  | .codecopy _ _ _ rest, k, ctx, _, _, h => walk_codecopy ok (walk_sound ok rest k ctx) h
  | .returndatacopy _ _ _ rest, k, ctx, _, _, h =>
    walk_returndatacopy ok (walk_sound ok rest k ctx) h
  | .returndatasize _ rest, k, ctx, _, _, h =>
    walk_returndatasize ok (walk_sound ok rest k ctx) h
  | .alloc _ _ rest, k, ctx, _, _, h => walk_alloc ok (walk_sound ok rest k ctx) h
  | .keccak _ _ _ rest, k, ctx, _, _, h => walk_keccak ok (walk_sound ok rest k ctx) h
  | .log _ _ _ rest, k, ctx, _, _, h => walk_log ok (walk_sound ok rest k ctx) h
  | .call _ _ _ _ _ _ _ _ rest, k, ctx, _, _, h =>
    walk_call ok (k rfl) (walk_sound ok rest (fun _ => k rfl) ctx) h
  | .create _ _ _ _ _ rest, k, ctx, _, _, h =>
    walk_create ok (k rfl) (walk_sound ok rest (fun _ => k rfl) ctx) h
  | .extcodesize _ _ rest, k, ctx, _, _, h => walk_extcodesize ok (walk_sound ok rest k ctx) h
  | .balance _ _ rest, k, ctx, _, _, h => walk_balance ok (walk_sound ok rest k ctx) h
  | .branch _ nonzero zero, k, ctx, _, _, h =>
    walk_branch ok (walk_sound ok nonzero (calls_left k) ctx)
      (walk_sound ok zero (calls_right k) ctx) h
  | .join _ _ body scope, k, _, _, _, h =>
    walk_join (walk_sound ok body (calls_left k)) (walk_sound ok scope (calls_right k)) h
  | .jump _ _, _, _, _, _, h => walk_jump ok h
  | .loop _ _ _ _ body after, k, _, _, _, h =>
    walk_loop ok (walk_sound ok body (calls_left k)) (walk_sound ok after (calls_right k)) h
  | .continue_ _, _, _, _, _, h => walk_continue ok h
  | .proc _ _ body scope, k, _, _, _, h =>
    walk_proc (walk_sound ok body (calls_left k)) (walk_sound ok scope (calls_right k)) h
  | .invoke _ _ _ rest, k, ctx, _, _, h => walk_invoke ok (walk_sound ok rest k ctx) h
  | .yield _, _, _, _, _, h => walk_yield ok h
  | .stop, _, _, _, _, h => walk_stop ok h
  | .ret _ _, _, _, _, _, h => walk_ret ok h
  | .revert _ _, _, _, _, _, h => walk_revert ok h
  | .limit .., _, _, _, _, h => walk_limit ok h
  | .panic _, _, _, _, _, h => walk_panic ok h
  | .bubble, _, _, _, _, h => walk_bubble ok h
  | .deploy, _, _, _, _, h => walk_deploy ok h

end Setting

/-- Memory with no byte reads as zeros. -/
theorem view_empty : Evm.Memory.view {} = fun _ => 0 := by
  funext j
  simp [Evm.Memory.view]

theorem loadWord_zeros (o : Nat) : Ir.Memory.loadWord (fun _ => 0) o = 0 := by
  simp only [Ir.Memory.loadWord, Ir.Memory.read]
  rfl

end Omegyu.Compile.Emit.Check

namespace Omegyu.Compile.Emit

open Omegyu Omegyu.Evm Check

/-- What the checker proves of code it accepts. -/
theorem check_sound {program : Ir.Code} {code : Array Instr} {cert : Certificate}
    (accepted : check program code cert = true) : Sound program code cert := by
  have verdicted : verdict program code cert = .ok () := by
    unfold check at accepted
    cases h : verdict program code cert with
    | ok u => rfl
    | error e => rw [h] at accepted; cases accepted
  obtain ⟨distinct, size, room, -, walked⟩ := verdict_inv verdicted
  intro codeEnd fuel depth block msg world c m start calls avoids
  let E : Setting :=
    { code, cert, codeEnd, block, msg, depth, start := world
      c := { c with cells := some ⟨cert.frame, cert.heapBase⟩ } }
  have ok : E.Ok :=
    { facts :=
        { address := start.address, caller := start.caller, origin := start.origin
          callvalue := start.callvalue, calldata := start.calldata, code := start.code
          codeEnd := start.codeEnd, sameBlock := start.sameBlock, sameTx := start.sameTx }
      guard := rfl
      distinct, room, runtimeSize := size }
  obtain ⟨ν, st⟩ := Table.lit_step (empty_models E.facts fun _ => 0) empty_wf (0 : U256)
  let f : Asm.Frame := { msg, block, world }
  let hidden : Hidden := { stack := [], floor := 0, words := fun _ => 0 }
  have zero : BitVec.ofNat 256 (m.heap - cert.heapBase) = 0 := by
    rw [start.heap, Nat.sub_self]
    rfl
  have rel : E.Rel Check.start ν 0 hidden f m ({} : Ir.Scope).vars :=
    { models := st.models
      wf := st.wf
      base :=
        { msg := rfl, block := rfl
          memory := fun a _ => by
            show Evm.Memory.view {} a = m.memory a
            rw [view_empty, start.memory]
          heap := Nat.le_of_eq start.heap.symm
          returned := start.returned.symm
          short := by rw [start.returned]; exact Nat.two_pow_pos 256
          world := start.mirrors }
      pc := rfl
      stack := rfl
      floor := Nat.zero_le _
      under := fun _ _ lt => absurd lt (Nat.not_lt_zero _)
      below := fun e mem => by simp [Check.start] at mem
      vars := fun v n get => by simp [Check.start] at get
      counterBelow := st.lt
      counter := by
        show Ir.Memory.loadWord (Evm.Memory.view {}) cert.frame = _
        rw [view_empty, loadWord_zeros]
        exact st.value.symm
      heapBelow := st.lt
      heap := st.value.trans zero.symm
      cells := fun o n mem => by simp [Check.start] at mem }
  have sc : E.Scoped {} {} (fun _ _ _ => .touched) ν Check.start.table.size 0 hidden :=
    { joins := fun j l get => by simp at get
      loop := fun l get => by simp at get
      procs := fun q sm get => by simp at get
      results := fun k get => by simp at get }
  have sim := Setting.walk_sound ok program
    (fun h => ⟨(calls h).call, (calls h).create⟩) {} Check.start [] walked ν 0 hidden f m {} _
    rel sc (fun r mem => by simp at mem)
  have good : E.Good f (program.run c {} m) := by
    rw [← Ir.Avoids.run_eq avoids start.cells]
    exact sim.resolve_left avoids
  exact good fuel

/-- `emittedChecked`'s code runs as the intermediate code. -/
theorem emittedChecked_sound {program : Ir.Code} {scratch runtimeSize : Nat}
    {code : Array Instr} {cert : Certificate}
    (h : emittedChecked program scratch runtimeSize = .ok (code, cert)) :
    Sound program code cert := by
  unfold emittedChecked at h
  obtain ⟨g, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · rename_i verdicted
    cases h
    exact check_sound (by simp only [check, verdicted]; rfl)
  · cases h

end Omegyu.Compile.Emit
