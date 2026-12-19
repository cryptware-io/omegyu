import Omegyu.Std.Crypto.Precompile.CurveLaw
import Omegyu.Std.Crypto.Precompile.Mixed

/-!
# Byte order and the KZG and BLAKE2F wire formats

Isolated mutations with passing controls

* Rotating by 31 broke `swap_digit`. Returning the unchanged word broke
  `swap64_eval`. Swapping counters, skipping byte reversal or inverting
  the final flag broke `block_bytes`.
* Selecting the wrong word or lane, or omitting output byte reversal
  broke `lane_ok`. Redirecting compression broke `blake2f_ok`.
* Swapping proof and commitment or swapping z and y broke `opening_bytes`.
  Changing either constant or redirecting the call broke `pointEvaluation_run`.
-/

namespace Omegyu.Std.Precompile

open Internal

namespace Endian

def exchange (d : Nat) (m x : U64) : U64 :=
  (x &&& m) <<< d ||| ((x >>> d) &&& m)

def swappedIndex (d : Nat) (m : U64) (i : Nat) := if m.getLsbD i then i + d else i - d

def Stage (d : Nat) (m : U64) : Prop :=
  ∀ i : Fin 64, (if m.getLsbD i then
    i.val + d < 64 ∧ (i.val < d ∨ m.getLsbD (i.val - d) = false)
    else d ≤ i.val ∧ m.getLsbD (i.val - d) = true)

instance (d : Nat) (m : U64) : Decidable (Stage d m) := by unfold Stage; infer_instance

theorem stage_bit (d : Nat) (m x : U64) (h : Stage d m) (i : Nat) (lt : i < 64) :
    (exchange d m x).getLsbD i = x.getLsbD (swappedIndex d m i) ∧ swappedIndex d m i < 64 := by
  have test := h ⟨i, lt⟩
  simp only at test
  simp only [exchange, swappedIndex, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, lt, decide_true]
  split at test
  · next bit =>
    rcases test with ⟨bound, hlt | zero⟩
    · simp [bit, hlt, bound, Nat.add_comm d i]
    · simp [bit, zero, bound, Nat.add_comm d i]
  · next bit =>
    simp [Bool.eq_false_iff.mpr bit, test.2, Nat.not_lt.mpr test.1]
    omega

def m1 : U64 := 0x00ff00ff00ff00ff
def m2 : U64 := 0x0000ffff0000ffff

def swap (x : U64) : U64 :=
  let z := exchange 16 m2 (exchange 8 m1 x)
  z <<< 32 ||| z >>> 32

theorem swap_digit (x : U64) (i j : Fin 8) :
    (swap x).getLsbD (8 * i.val + j.val) = x.getLsbD (8 * (7 - i.val) + j.val) := by
  let k := 8 * i.val + j.val
  let z := exchange 16 m2 (exchange 8 m1 x)
  let r := if k < 32 then 32 + k else k - 32
  have lt : k < 64 := by unfold k; omega
  have rot : (swap x).getLsbD k = z.getLsbD r := by
    change (z <<< 32 ||| z >>> 32).getLsbD k = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases lo : k < 32
    · simp [r, lo]
    · simp [r, lo, lt, BitVec.getLsbD_of_ge z _ (show 64 ≤ 32 + k by omega)]
  obtain ⟨a, ha⟩ := stage_bit 16 m2 (exchange 8 m1 x) (by decide +kernel) r (by unfold r; split <;> omega)
  have b := stage_bit 8 m1 x (by decide +kernel) _ ha
  have order : ∀ i j : Fin 8, let k := 8 * i.val + j.val
    swappedIndex 8 m1 (swappedIndex 16 m2 (if k < 32 then 32 + k else k - 32)) =
      8 * (7 - i.val) + j.val := by decide +kernel
  exact rot.trans (a.trans (b.1.trans (congrArg x.getLsbD (order i j))))

abbrev be64 (x : U64) := Bytes.bigEndian (n := ⟨64, by decide⟩) x rfl

theorem get_be (x : U64) (i : Nat) (lt : i < (be64 x).length) :
    (be64 x)[i].toNat = ((x >>> (8 * (7 - i))).setWidth 8).toNat := by
  simp only [be64, Bytes.bigEndian, Bytes.ofWord, List.getElem_drop, List.getElem_map,
    List.getElem_range, Bytes.ofWordAt, UInt8.toNat_ofNat', BitVec.toNat_setWidth_of_le
      (show 64 ≤ 256 by decide), BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  change x.toNat / 256 ^ (31 - (24 + i)) % 256 % 256 = _
  rw [Nat.mod_mod, show 31 - (24 + i) = 7 - i by omega, show (256 : Nat) = 2 ^ 8 by decide,
    ← Nat.pow_mul]

theorem swap_bytes (x : U64) : be64 (swap x) = (be64 x).reverse := by
  have len : ∀ y, (be64 y).length = 8 := fun y => Bytes.length_bigEndian _ _
  apply List.ext_getElem (by simp [len])
  intro i hi _
  rw [List.getElem_reverse]
  apply UInt8.toNat_inj.mp
  rw [get_be, get_be]
  have small : i < 8 := by rwa [len] at hi
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight, len]
  exact swap_digit x ⟨7 - i, by omega⟩ ⟨j, hj⟩

theorem swap_swap (x : U64) : swap (swap x) = x := by
  have wire : be64 (swap (swap x)) = be64 x := by rw [swap_bytes, swap_bytes, List.reverse_reverse]
  have h := congrArg Bytes.toNat wire
  simp only [be64, Bytes.toNat_bigEndian] at h
  exact BitVec.eq_of_toNat_eq h

variable {c : Context}

theorem swap64_eval {x : U64} {e : Expr Ty.denote .u64} (arg : e.eval c = .ok x) :
    e.swap64.eval c = .ok (swap x) := by
  simp only [Expr.swap64, evm_simp, arg]
  rfl

theorem little (x : U64) :
    ((Expr.var (V := Ty.denote) (τ := .u64) x).swap64.packBE).eval c =
      .ok (be64 x).reverse := by
  rw [← swap_bytes]
  simp only [Expr.packBE, evm_simp, swap64_eval (x := x) (e := .var x) (c := c) rfl]

end Endian

open Endian

variable {ι : Operand} {c : Context} {st : State}

structure Block where
  rounds : U32
  state : Vector U64 8
  block : Vector U64 16
  low : U64
  high : U64
  finalBlock : Bool

def Block.expr (b : Block) : Blake Ty.denote :=
  ⟨.var b.rounds, b.state.map .var, b.block.map .var, .var b.low, .var b.high, .var b.finalBlock⟩

def Block.bytes (b : Block) : Bytes :=
  Bytes.bigEndian (n := ⟨32, by decide⟩) b.rounds rfl ++
    (b.state.toList ++ b.block.toList ++ [b.low, b.high]).flatMap (fun w => (be64 w).reverse) ++
    [if b.finalBlock then 1 else 0]

private theorem lanes (xs : List U64) (flag : Bool) :
    Encodes c ((xs.map fun x => (Expr.var (τ := .u64) x).swap64.packBE) ++
        [((Expr.un (UnOp.boolToUint (n := ⟨8, by decide⟩)) (.var flag))).packBE])
      (xs.flatMap (fun w => (be64 w).reverse) ++ [if flag then 1 else 0]) := by
  induction xs with
  | nil =>
    have last : ((Expr.un (V := Ty.denote) (UnOp.boolToUint (n := ⟨8, by decide⟩))
        (.var flag)).packBE).eval c = .ok [if flag then 1 else 0] := by cases flag <;> rfl
    simpa using (Encodes.cons last .nil)
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc]
    exact .cons (little x) ih

theorem block_bytes (b : Block) : b.expr.encode.eval c = .ok b.bytes := by
  unfold Blake.encode Block.expr Block.bytes
  rw [List.append_assoc]
  simp only [Vector.toList_map, List.map_append, List.map_map, List.map_cons, List.map_nil,
    Function.comp_def, List.append_assoc]
  apply Encodes.combine_ok
  apply Encodes.cons
  · rfl
  · simpa [List.map_append, List.append_assoc] using
      lanes (c := c) (b.state.toList ++ b.block.toList ++ [b.low, b.high]) b.finalBlock

/-- Each consecutive 64-bit group in the native reply denotes a lane in
little-endian order. Lane zero occupies the top eight bytes of word zero. -/
def Lane (w : U256) (i : Fin 8) (x : U64) : Prop :=
  (be64 x).reverse = be64 ((w >>> (192 - 64 * (i.val % 4))).setWidth 64)

theorem lane_ok (u v : U256) {out : Expr Ty.denote .bytes}
    (value : out.eval c = .ok (Bytes.unpack [u, v])) (i : Fin 8) :
    ∃ x, (Blake.lane out i).eval c = .ok x ∧ Lane (if i.val < 4 then u else v) i x := by
  let w := if i.val < 4 then u else v
  let k := 64 * (3 - i.val % 4)
  have read : (out.chunk (.const (BitVec.ofNat 256 (i.val / 4)))).eval c = .ok w := by
    by_cases lt : i.val < 4
    · rw [show i.val / 4 = 0 by omega, chunk_at value (by simp) (by decide)]
      simp [w, lt]
    · rw [show i.val / 4 = 1 by omega, chunk_at value (by simp) (by decide)]
      simp [w, lt]
  let y := (w >>> k).setWidth 64
  refine ⟨swap y, swap64_eval ?_, ?_⟩
  · simp [evm_simp, read]
    change (w >>> (BitVec.ofNat 256 k).toNat).setWidth 64 = y
    rw [show (BitVec.ofNat 256 k).toNat = k from Nat.mod_eq_of_lt (by unfold k; omega)]
  · unfold Lane
    rw [swap_bytes, List.reverse_reverse, show 192 - 64 * (i.val % 4) = k by unfold k; omega]

theorem blake2f_ok (b : Block) (u v : U256)
    (reply : c.oracle.staticCall c.toEnv 9 b.bytes st = (true, Bytes.unpack [u, v])) :
    Returns c st (blake2f (ι := ι) b.expr) (fun result => ∀ i : Fin 8, ∃ x,
      result[i].eval c = .ok x ∧ Lane (if i.val < 4 then u else v) i x) := by
  refine (exactWords (terms := 1) (t := .blake2f) (size := 64) (block_bytes b) reply rfl).bind
    fun out value => Returns.pure ?_
  intro i
  simpa using lane_ok u v value i

structure Opening where
  versionedHash : U256
  z : U256
  y : U256
  commitment : U128 × U256
  proof : U128 × U256

def Opening.expr (o : Opening) : Kzg Ty.denote :=
  ⟨.var o.versionedHash, .var o.z, .var o.y,
   ⟨.var o.commitment.1, .var o.commitment.2⟩, ⟨.var o.proof.1, .var o.proof.2⟩⟩

private def compressed (p : U128 × U256) : Bytes :=
  Bytes.bigEndian (n := ⟨128, by decide⟩) p.1 rfl ++ Bytes.ofWord p.2

def Opening.bytes (o : Opening) : Bytes :=
  Bytes.unpack [o.versionedHash, o.z, o.y] ++ compressed o.commitment ++ compressed o.proof

theorem opening_bytes (o : Opening) : o.expr.encode.eval c = .ok o.bytes := by
  simp [Kzg.encode, Opening.expr, Opening.bytes, compressed, Compressed.encode,
    evm_simp, Expr.asWord, Expr.packBE, Bytes.unpack]

private theorem width : (256 : Fin 257).val = 256 := rfl

/-- Both words are required, even on a successful native call. -/
theorem pointEvaluation_run (o : Opening) (count prime : U256)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant .pointEvaluation 1⟩ 10 o.bytes st =
      (true, Bytes.unpack [count, prime])) (ρ : Ty) (k : Unit → Stmt Ty.denote ι ρ) :
    (pointEvaluation o.expr ρ k).run c st =
      if count = 4096 ∧ prime =
          0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
      then (k ()).run c st else .error (malformedAt 10) := by
  unfold pointEvaluation
  rw [Code.bind_apply]
  obtain ⟨out, value, eq⟩ := exactBytes_ok (terms := 1) (t := .pointEvaluation) (size := 64)
    _ (opening_bytes o) reply (by rw [Bytes.length_unpack]; rfl) (ρ := ρ)
  rw [eq]
  have first : (out.chunk 0).eval c = .ok count :=
    chunk_at value (i := 0) (by simp) (by decide)
  have second : (out.chunk 1).eval c = .ok prime :=
    chunk_at value (i := 1) (by simp) (by decide)
  simp [evm_simp, width] at first second
  simp [evm_simp, width, first, second, malformed]
  split <;> simp_all [evm_simp] <;> rfl

end Omegyu.Std.Precompile
