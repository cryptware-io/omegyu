import Omegyu.Std.History
import Omegyu.Evm.Prague.History.Law
import Omegyu.Logic.Simp
import Omegyu.Logic.BigEndian

/-!
# Supplying previous block hashes in a source proof

The static response models the active EIP-2935 contract with sufficient
gas. The parent hashes are inputs. The laws do not authenticate headers.

With a passing control, changing the input height or inverting the
success check broke `read_ok` and `read_failed`. Accepting a 31-byte
reply broke `wrong_size`, and reading word one broke `read_ok`.
Dropping the parent broke both ancestor laws. Replacing the contract
with the opcode broke `read_ancestor` and `read_outside`. Always querying
the parent instead of the requested height broke `blockHash_zero`.
-/

namespace Omegyu.Std.History

open Dsl Evm.Prague

variable {ι : Operand} {c : Context} {s : State} {e : Expr Ty.denote .u256} {height hash : U256}
  {ρ : Ty} (k : Expr Ty.denote .bytes32 → Stmt Ty.denote ι ρ)

def unavailable : Failure := .error Error.HistoryUnavailable.decl []

/-- A raw response is usable only on success with exactly one word. -/
theorem read_ok (arg : e.eval c = .ok height)
    (answered : c.oracle.staticCall c.toEnv address (Bytes.ofWord height) s =
      (true, Bytes.ofWord hash)) :
    (read e ρ k).run c s = (k (.var hash)).run c s := by
  simp [read, evm_simp, Expr.packBE, Expr.length, Expr.chunk, Expr.asBytes32,
    Values.get, arg, answered, Bytes.pack_ofWord,
    show (Bytes.ofWord hash).length = 32 by simp [Bytes.ofWord], Ty.u256]
  exact fun bad => absurd rfl bad

theorem read_failed {output : Bytes} (arg : e.eval c = .ok height)
    (failed : c.oracle.staticCall c.toEnv address (Bytes.ofWord height) s = (false, output)) :
    (read e ρ k).run c s = .error unavailable := by
  simp [read, evm_simp, Expr.packBE, Values.get, arg, failed]
  rfl

theorem wrong_size {output : Bytes} (arg : e.eval c = .ok height)
    (answered : c.oracle.staticCall c.toEnv address (Bytes.ofWord height) s = (true, output))
    (wrong : BitVec.ofNat 256 output.length ≠ BitVec.ofNat 256 32) :
    (read e ρ k).run c s = .error unavailable := by
  simp [read, evm_simp, Expr.packBE, Expr.length, Values.get, arg, answered]
  split
  · rename_i eq; exact absurd eq wrong
  · rfl

variable {number : U256} {parents : List U256} {activation : Nat}

private theorem decoded (h : U256) : Bytes.toWord (Bytes.ofWord h) = h := by
  simpa using Bytes.toWord_ofWord_append h []

/-- In a larger handler the read passes the specified hash to the rest
of the program, with the same state. The parent has index zero. -/
theorem read_ancestor (base : Context) (ordinary : base.self ≠ SystemCall.sender)
    (arg : e.eval (base.withHistory number parents activation) = .ok height)
    (i : Nat) (atHeight : height.toNat + (i + 1) = number.toNat)
    (recent : i < window) (known : parents[i]? = some hash)
    (recorded : activation ≤ height.toNat + 1) :
    (read e ρ k).run (base.withHistory number parents activation) s =
      (k (.var hash)).run (base.withHistory number parents activation) s := by
  apply read_ok k arg
  have depth : number.toNat - height.toNat - 1 = i := by omega
  have active : ¬ number.toNat < activation := by omega
  have range : height.toNat < number.toNat ∧ number.toNat ≤ height.toNat + window := by omega
  simp [Context.withHistory, reply, active, ordinary, Evm.Prague.History.lookup,
    Evm.Prague.History.inRange, decoded, range, depth, recorded, known,
    show (Bytes.ofWord height).length = 32 by simp [Bytes.ofWord]]

/-- An out-of-range request reverts, even if older entries were supplied. -/
theorem read_outside (base : Context)
    (arg : e.eval (base.withHistory number parents activation) = .ok height)
    (active : activation ≤ number.toNat)
    (outside : number.toNat ≤ height.toNat ∨ height.toNat + window < number.toNat) :
    (read e ρ k).run (base.withHistory number parents activation) s = .error unavailable := by
  apply read_failed k (output := []) arg
  have bad : ¬ (height.toNat < number.toNat ∧ number.toNat ≤ height.toNat + window) := by omega
  simp [Context.withHistory, reply, Nat.not_lt.mpr active,
    Evm.Prague.History.lookup, Evm.Prague.History.inRange, decoded, bad]

/-- The opcode and the system contract share the same supplied ancestors. -/
theorem blockHash_ancestor (base : Context)
    (arg : e.eval (base.withHistory number parents activation) = .ok height)
    (i : Nat) (atHeight : height.toNat + (i + 1) = number.toNat)
    (recent : i < 256) (known : parents[i]? = some hash) :
    (blockHash e).eval (base.withHistory number parents activation) = .ok hash := by
  have eq := Evm.Block.hashAt_ancestor (base.withHistory number parents activation).toBlock
    height i hash atHeight recent known
  simp [blockHash, evm_simp, arg, eq]

/-- A contract sees zero for a current or future height, an ancestor
outside the opcode window, or a hash absent from a partial history. -/
theorem blockHash_zero (base : Context)
    (arg : e.eval (base.withHistory number parents activation) = .ok height)
    (unavailable : number.toNat ≤ height.toNat ∨
      height.toNat + min 256 parents.length < number.toNat) :
    (blockHash e).eval (base.withHistory number parents activation) = .ok 0 := by
  have zero : (base.withHistory number parents activation).toBlock.hashAt height = 0 := by
    let b := (base.withHistory number parents activation).toBlock
    change b.hashAt height = 0
    by_cases outside : number.toNat ≤ height.toNat ∨ height.toNat + 256 < number.toNat
    · exact Evm.Block.hashAt_outside b height outside
    have missing : b.history[number.toNat - height.toNat - 1]? = none :=
      List.getElem?_eq_none (show parents.length ≤ number.toNat - height.toNat - 1 by omega)
    have current : b.number = number := rfl
    simp [Evm.Block.hashAt, current, missing]
  simp [blockHash, evm_simp, arg, zero]
  rfl

end Omegyu.Std.History
