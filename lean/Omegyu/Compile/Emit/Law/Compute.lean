import Omegyu.Compile.Emit.Check
import Omegyu.Evm.Law.Power
import Omegyu.Compile.Emit.Law.Memory
import Omegyu.Compile.Emit.Law.Table

/-!
# Intermediate code's operations as the machine computes them

Each operation of intermediate code is the machine's operation the checker
reads it as (`op1`, `op2`, `op3`, `envOp`), computing the same word
(`compute_op2` and the others).  The machine's `EXP` squares and multiplies
256 times. The shared theorem `Evm.Op.expMod_eq` establishes its value.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `op2` reads `sgt` as `slt` | `compute_op2` |
| `envOp` reads `origin` as `caller` | `compute_env` |

In isolated copies of `envOp`, reading the timestamp for PREVRANDAO or
the base fee for BLOBBASEFEE or GASPRICE broke `compute_env`. Reading
a block hash for BLOBHASH broke `compute_input`. The controls passed.
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

theorem compute_exp (msg : Message) (block : Block) (x y : U256) :
    compute msg block .exp [x, y] = some (Op.expMod x y) := rfl

/-- A pure operation leaves the word `compute` finds, in any scene. -/
theorem plan_pure {o : Op} (pure : pureOp o = true) (msg : Message) (block : Block)
    {ws : List U256} (len : ws.length = o.takes) :
    ∃ v, compute msg block o ws = some v ∧
      ∀ s, o.plan msg block s ws = .reach [] fun _ => .next [v] s := by
  cases o <;> (try simp [pureOp, arithmetic] at pure)
  all_goals
    rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ws⟩⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil, Op.takes] at len <;>
      first | omega | exact ⟨_, rfl, fun _ => rfl⟩

theorem compute_op1 (msg : Message) (block : Block) (o : Ir.Op1) (x : U256) :
    compute msg block (op1 o) [x] = some (o.eval x) := by
  cases o <;> rfl

theorem compute_op2 (msg : Message) (block : Block) (o : Ir.Op2) (x y : U256) :
    compute msg block (op2 o) [x, y] = some (o.eval x y) := by
  cases o
  case exp => rw [op2, compute_exp, Op.expMod_eq]; rfl
  all_goals rfl

theorem compute_op3 (msg : Message) (block : Block) (o : Ir.Op3) (x y z : U256) :
    compute msg block (op3 o) [x, y, z] = some (o.eval x y z) := by
  cases o <;> rfl

/-- The facts of the call that intermediate code reads, as the machine's
message and block have them; `runtimeSize` is what the end of the code is
short of where a constructor's arguments start. -/
structure Facts.Matches (F : Facts) (runtimeSize : Nat) (c : Ir.Context) : Prop where
  address : c.address = F.msg.self
  caller : c.caller = F.msg.caller
  origin : c.origin = F.msg.origin
  callvalue : c.callvalue = F.msg.value
  calldata : c.calldata = F.msg.data
  code : c.code = F.msg.code
  codeEnd : c.codeEnd = F.codeEnd + runtimeSize
  sameBlock : c.block = F.block
  sameTx : c.tx = F.msg.tx

theorem compute_env {F : Facts} {runtimeSize : Nat} {c : Ir.Context}
    (facts : F.Matches runtimeSize c) {e : Ir.Env} (h : e ≠ .codeEnd) :
    compute F.msg F.block (envOp e) [] = some (e.eval c) := by
  cases e
  case codeEnd => exact absurd rfl h
  all_goals
    simp only [Ir.Env.eval, facts.address, facts.caller, facts.origin, facts.callvalue,
      facts.calldata, facts.code, facts.sameBlock, facts.sameTx]
    rfl

theorem compute_input {F : Facts} {runtimeSize : Nat} {c : Ir.Context}
    (facts : F.Matches runtimeSize c) (op : Ir.Input) (x : U256) :
    compute F.msg F.block (inputOp op) [x] = some (op.eval c x) := by
  cases op
  · rw [Ir.Input.eval, facts.calldata, ← slicePadded_eq_padded]
    rfl
  · rw [Ir.Input.eval, facts.sameBlock]; rfl
  · rw [Ir.Input.eval, facts.sameTx]; rfl

end Omegyu.Compile.Emit.Check
