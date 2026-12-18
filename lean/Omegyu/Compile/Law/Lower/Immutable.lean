import Omegyu.Compile.Lower.Immutable
import Omegyu.Compile.Law.Lower.Scratch
import Omegyu.Compile.Law.Lower.CopiedValues

/-!
# Installing and reading constructor values

These are laws of the intermediate code. The constructor arguments can
have any length. The assembled runtime need not be word aligned.

The unmodified control passed. Copying from the start of the arguments,
reversing the values or returning 31 bytes per word broke `install_run`.
Advancing the index by one, copying 31 bytes or loading at byte one
broke `read_run`.
-/

namespace Omegyu.Compile.Immutable

open Sim

theorem copy_runtime (ctor runtime args : ByteArray) :
    Ir.padded (ctor ++ runtime ++ args) ctor.size runtime.size = runtime := by
  rw [padded_prefix _ _ _ (by simp only [ByteArray.size_append]; omega)]
  apply ByteArray.ext_toList
  simp only [toList_extract, toList_append, List.drop_zero, Nat.sub_zero,
    ByteArray.size_append, List.append_assoc]
  have len (b : ByteArray) : b.data.toList.length = b.size := Array.length_toList
  rw [← len ctor, List.drop_left, List.take_take, Nat.min_eq_left (by omega),
    ← len runtime, List.take_left]

/-- Exactly the executable prefix and the words computed at the end
of the constructor are returned. Only scratch memory changes. -/
theorem install_run (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)
    (ctor runtime args : ByteArray) (values : List Ir.Expr)
    (code : c.code = ctor ++ runtime ++ args) (endAt : c.codeEnd = ctor.size + runtime.size)
    (short : c.codeEnd < 2 ^ 256) (fits : runtime.size + 32 * values.length < 2 ^ 256)
    (guard : ∀ g, c.cells = some g → runtime.size + 32 * values.length ≤ g.lo) :
    (install runtime.size values).run c s m =
      let image := runtime ++ wordBytes (values.map (·.eval c s.vars))
      .returned image { m with memory := m.memory.write 0 image } := by
  have offset : ((BitVec.ofNat 256 c.codeEnd) - BitVec.ofNat 256 runtime.size).toNat =
      ctor.size := by
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, Codec.toNat_lit (by omega), Codec.toNat_lit short]; omega),
      Codec.toNat_lit short, Codec.toNat_lit (by omega)]
    omega
  have miss (n : Nat) (le : n ≤ runtime.size + 32 * values.length) :
      Ir.Cells.hit c.cells 0 n = false := Ir.Cells.hit_below guard (by omega)
  have zero : (BitVec.ofNat 256 0).toNat = 0 := rfl
  have size : (BitVec.ofNat 256 runtime.size).toNat = runtime.size := Codec.toNat_lit (by omega)
  unfold install
  rw [Ir.Code.run]
  simp only [lit, Ir.Expr.eval, Ir.Env.eval, Ir.Op2.eval, zero, size, miss runtime.size (by omega),
    Bool.false_eq_true, ↓reduceIte, offset, code, copy_runtime]
  rw [run_storeWords c s _ _ _ _ fits guard, Ir.Code.run]
  let suffix := wordBytes (values.map (·.eval c s.vars))
  have written := Ir.Memory.write_append m.memory 0 runtime suffix
  have readBack := Ir.Memory.read_write_self m.memory 0 (runtime ++ suffix)
  unfold suffix at written readBack
  rw [ByteArray.size_append, size_wordBytes, List.length_map] at readBack
  rw [Nat.zero_add] at written
  simp only [Ir.Expr.eval, zero, Codec.toNat_lit fits, miss _ (Nat.le_refl _),
    Bool.false_eq_true, ↓reduceIte, written, readBack]

/-- A valid index yields the corresponding constructor word. -/
theorem read_run (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)
    (runtime : ByteArray) (values : List U256) (i : Nat) (v : Ir.Var) (rest : Ir.Code)
    (code : c.code = runtime ++ wordBytes values) (endAt : c.codeEnd = runtime.size)
    (short : c.code.size < 2 ^ 256) (inside : i < values.length)
    (guard : ∀ g, c.cells = some g → 32 ≤ g.lo) :
    (read i v rest).run c s m =
      rest.run c { s with vars := s.vars.set v values[i] }
        { m with memory := m.memory.write 0 (Ir.padded c.code (c.codeEnd + 32 * i) 32) } := by
  rw [code, ByteArray.size_append, size_wordBytes] at short
  have offset : ((plus (.env .codeEnd) (32 * i)).eval c s.vars).toNat =
      c.codeEnd + 32 * i := by
    rw [Codec.eval_plus, Ir.Expr.eval, Ir.Env.eval, BitVec.toNat_add,
      Codec.toNat_lit (by omega), Codec.toNat_lit (by omega), Nat.mod_eq_of_lt (by omega)]
  have miss := Ir.Cells.hit_below (offset := 0) (size := 32) guard (by decide)
  let data := Ir.padded c.code (c.codeEnd + 32 * i) 32
  have len : data.size = 32 := Array.size_ofFn ..
  have loaded : (m.memory.write 0 data).loadWord 0 = values[i] := by
    have back := Ir.Memory.read_write_self m.memory 0 data
    rw [len] at back
    rw [Ir.Memory.loadWord, back]
    have eq := bytesWords_append runtime values
    have atWord := List.getElem_of_eq eq (i := i) (by rw [eq]; exact inside)
    simpa only [bytesWords, List.getElem_map, List.getElem_range, data, code, endAt,
      Codec.padded_eq] using atWord
  unfold data at loaded
  unfold read
  rw [Ir.Code.run]
  simp only [offset, lit, Ir.Expr.eval, show (BitVec.ofNat 256 0).toNat = 0 from rfl,
    show (BitVec.ofNat 256 32).toNat = 32 from rfl, miss, Bool.false_eq_true, ↓reduceIte,
    Ir.Code.run, loaded]

end Omegyu.Compile.Immutable
