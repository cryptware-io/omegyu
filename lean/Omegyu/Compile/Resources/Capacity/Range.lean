import Omegyu.Compile.Law.Codec.Source
import Omegyu.Evm.Resource.Stack.Input

/-!
# Bounds on the operands of capacity checks

The free pointer is an allocation cursor. The active memory height in
the gas model is the highest byte touched. They need not coincide.
Reuse the bytecode inspector's word intervals and calldata facts to
track the cursor separately, including the padding of each allocation.
-/

namespace Omegyu.Compile.Capacity

open Evm.Gas

/-- Branches share an immutable register file. A read or a write costs
logarithmic time even when every operand reads the oldest binding. -/
structure Registers where
  fallback : Stack.Value
  values : Std.TreeMap Ir.Var Stack.Value := {}

def Registers.get (v : Registers) (i : Ir.Var) : Stack.Value :=
  v.values[i]?.getD v.fallback

/-- These values never depend on the size of a call's return buffer. -/
def Describes (v : Registers) (ρ : Ir.Vars) : Prop := ∀ i, (v.get i).Holds 0 (ρ i)

def put (v : Registers) (i : Ir.Var) (x : Stack.Value) : Registers :=
  { v with values := v.values.insert i x }

theorem Describes.put {v : Registers} {ρ : Ir.Vars} (h : Describes v ρ)
    (i : Ir.Var) {x : U256} {a : Stack.Value} (hx : a.Holds 0 x) :
    Describes (Capacity.put v i a) (ρ.set i x) := by
  intro j
  simp only [Registers.get, Capacity.put, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq,
    Ir.Vars.set, eq_comm (a := i) (b := j)]
  split
  · exact hx
  · exact h _

def binary (op : Ir.Op2) (a b : Stack.Value) : Stack.Value :=
  match op with
  | .or => a.bitor b
  | .xor => a.bitxor b
  | .eq => a.equal b
  | .add => a.add b
  | .sub => a.sub b
  | .mul => a.mul b
  | .lt => a.lt b
  | .gt => b.lt a
  | .shl => a.shl b
  | .shr => a.shr b
  | .and => a.mask b
  | _ => a.binary op.eval b

theorem binary_holds (op : Ir.Op2) {a b : Stack.Value} {x y : U256}
    (h : a.Holds 0 x) (k : b.Holds 0 y) :
    (binary op a b).Holds 0 (op.eval x y) := by
  cases op <;> first
    | exact h.bitor k
    | exact h.bitxor k
    | exact h.equal k
    | exact h.add k
    | exact h.sub k
    | exact h.mul k
    | exact h.lt k
    | exact k.lt h
    | exact h.shl k
    | exact h.shr k
    | exact h.mask k
    | exact h.binary k (Ir.Op2.eval _)

def value (input : Stack.Input) (v : Registers) : Ir.Expr → Stack.Value
  | .lit n => .const n
  | .var i => v.get i
  | .env .calldatasize => input.size
  | .input .calldata e => input.read (value input v e)
  | .un op e => (value input v e).unary op.eval
  | .bin op a b => binary op (value input v a) (value input v b)
  | _ => .any

theorem value_holds {input : Stack.Input} {msg : Evm.Message} {c : Ir.Context}
    {v : Registers} {ρ : Ir.Vars} (data : c.calldata = msg.data)
    (facts : input.Holds msg) (vars : Describes v ρ) (e : Ir.Expr) :
    (value input v e).Holds 0 (e.eval c ρ) := by
  induction e with
  | lit => rfl
  | var => exact vars _
  | env op =>
    cases op with
    | calldatasize =>
      change input.size.Holds 0 (BitVec.ofNat 256 c.calldata.size)
      rw [data]
      exact facts.size _
    | _ => exact Stack.Value.unknown ..
  | input op e ih =>
    cases op with
    | calldata =>
      change (input.read (value input v e)).Holds 0 (Ir.Input.calldata.eval c (e.eval c ρ))
      rw [Ir.Input.eval, data, Codec.padded_eq]
      exact facts.read ih
    | _ => exact Stack.Value.unknown ..
  | un op e ih => exact ih.unary op.eval
  | bin op a b ha hb => exact binary_holds op ha hb
  | tern => exact Stack.Value.unknown ..

/-- An unknown heap at a control-flow merge gives no numeric restriction. -/
abbrev Ceiling := Option Nat

def Below (heap : Ceiling) (cursor : Nat) : Prop :=
  ∀ hi, heap = some hi → cursor ≤ hi

def address : Ceiling → Stack.Value
  | none => .any
  | some n => .range 0 n

def reserve (heap : Ceiling) (size : Stack.Value) : Ceiling :=
  heap.map (· + (size.upper + 31) / 32 * 32)

theorem Below.address {heap : Ceiling} {cursor : Nat} (h : Below heap cursor) :
    (Capacity.address heap).Holds 0 (BitVec.ofNat 256 cursor) := by
  cases heap with
  | none => exact Stack.Value.unknown ..
  | some n =>
    exact ⟨Nat.zero_le _, by rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) (h n rfl)⟩

theorem Below.reserve {heap : Ceiling} {cursor : Nat} (h : Below heap cursor)
    {size : Stack.Value} {bytes : U256} (fits : size.Holds 0 bytes) :
    Below (Capacity.reserve heap size) (cursor + (bytes.toNat + 31) / 32 * 32) := by
  intro n eq
  cases heap with
  | none => contradiction
  | some k =>
    cases eq
    dsimp only
    have := h k rfl
    have := fits.upper
    omega

/-- A successful test excludes a genuine overflow even if the branch
that reports it has not been proven unreachable. -/
def fits (b : Ir.Bound) (a n : Stack.Value) : Bool :=
  match b with
  | .allocation | .encoding => decide (a.upper + n.upper < 2^64)
  | .minimum bytes => decide (bytes < 2^64)
  | .length => decide (a.upper + 1 < 2^256)

theorem fits_sound {b : Ir.Bound} {a n : Stack.Value} {x y : U256}
    (start : a.Holds 0 x) (size : n.Holds 0 y) (ok : fits b a n) :
    ¬(b.demand x y).Exceeds := by
  have := start.upper
  have := size.upper
  cases b <;> simp only [fits, decide_eq_true_eq, Ir.Bound.demand, Ir.Demand.Exceeds] at * <;> omega

end Omegyu.Compile.Capacity
