import Omegyu.Compile.Law.Lower.Immutable
import Omegyu.Compile.Law.Lower.Stmt
import Omegyu.Compile.Law.Codec.Load

/-!
# Typed reads of a constructor result

One CODECOPY brings the encoded result into scratch memory. Its words
are bound to fresh variables before the continuation can reuse scratch.

In isolation `immutable_ok` rejected copying from CODESIZE, copying to
byte one, loading at byte one, using 31 bytes per word or reserving no
scratch. The unchanged control passed.
-/

namespace Omegyu.Compile.Sim

open LowerM

theorem write_wordBytes (M : Ir.Memory) (offset : Nat) (ws : List U256) :
    M.write offset (wordBytes ws) = storedAt M offset ws := by
  induction ws generalizing M offset with
  | nil => rw [wordBytes_nil, Ir.Memory.write_empty, storedAt]
  | cons w ws ih =>
    rw [wordBytes_cons, ← Ir.Memory.write_append, U256.size_toBytes, ih, storedAt]
    rfl

/-- At runtime the frame reads the typed result its code ends with. -/
theorem ReadsInstalled.of_constants {ctx : Context} {c : Ir.Context} {ι : Operand}
    (loaded : Constants ctx c ι.ty) : ReadsInstalled ctx c ι := by
  obtain ⟨fixed, endSmall, v, pre, words, codeEq, endAt⟩ := loaded
  refine ⟨fixed, endSmall, v, pre, .empty, ?_, ?_, endAt⟩
  · rw [words, Ty.decode_encode ι.ty v (ι.ty.fits_of_static v fixed)]
  · rw [ByteArray.append_empty, codeEq, words]

/-- A constructor reads no installed value: its executable code ends
where the arguments begin. -/
theorem ReadsInstalled.of_initCode {ctx : Context} {c : Ir.Context} {image : ByteArray}
    (init : InitCode c image) (short : c.codeEnd < 2 ^ 256) :
    ReadsInstalled ctx c Operand.unit := by
  obtain ⟨_, ctor, args, code, endAt⟩ := init
  refine ⟨rfl, short, (), ctor ++ image, args, rfl, ?_, ?_⟩
  · have none : wordBytes (Operand.unit.ty.encode ()) = .empty := rfl
    rw [code, none, ByteArray.append_empty]
  · rw [endAt, ByteArray.size_append]

namespace Setting

variable {S : Setting}

/-- Reading the installed result yields the constructor's typed value
and preserves all live memory, variables and accounts. -/
theorem immutable_ok {ι : Operand} (loaded : ReadsInstalled S.ctx S.c ι)
    (Γ : Pairs Ty.denote Words) (tail : Bool) :
    S.StmtOk Γ (.immutable (ι := ι)) .immutable tail := by
  intro g use P K ready below ok
  simp only [stmt, withStorageTags]
  refine Sat.ite' (fun tags => ?_) (fun _ => Sat.throw')
  refine Sat.bind (Sat.reserve' (Sat.bind (loadAt_sat ι.ty.size (lit 0)
    fun g₁ le₁ next => ?_)))
  let vs := List.range' g.nextVar ι.ty.size
  have len : vs.length = ι.ty.size := List.length_range'
  have above : ∀ v ∈ vs, g.nextVar ≤ v := fun _ mem => (List.mem_range'_1.mp mem).1
  have reads : Reads g₁.nextVar (vs.map .var) := by rw [next]; exact reads_range _ _
  refine (Sat.le ((ok (vs.map .var) g₁ ((le_reserve _ _).trans le₁) reads).mono
    fun code g₂ runs le₂ => Sat.pure' ?_))
  intro bound s st m env heap world pre scope
  obtain ⟨fixed, endSmall, v, prefixCode, suffix, decoded, codeEq, endAt⟩ := loaded
  have source : (Stmt.immutable (ι := ι)).run S.ctx st = .ok (v, st) := by
    rw [Stmt.run, decoded]
  have space : 32 * ι.ty.size ≤ S.lo :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans le₁.scratch (Nat.le_trans le₂.scratch bound))
  have small : 32 * ι.ty.size < 2 ^ 256 := by
    have := heap.high
    have := heap.low
    omega
  have length := Ty.length_encode ι.ty v fixed
  have data := Immutable.copy_runtime prefixCode (wordBytes (ι.ty.encode v)) suffix
  rw [size_wordBytes, length, ← codeEq, ← endAt] at data
  have miss : Ir.Cells.hit S.c.cells 0 (32 * ι.ty.size) = false :=
    Ir.Cells.hit_below S.guard (by omega)
  dsimp only
  rw [source, Ir.Code.run]
  simp only [Ir.Expr.eval, Ir.Env.eval, lit, Codec.toNat_lit endSmall, Codec.toNat_lit small,
    show (BitVec.ofNat 256 0).toNat = 0 from rfl, miss, Bool.false_eq_true, ↓reduceIte, data,
    write_wordBytes]
  rw [run_loadsAt S.c code vs (.lit (BitVec.ofNat 256 0)) s _ 0
    (fun cells found => .inr (by
      rw [len, Nat.zero_add]; exact Nat.le_trans space (S.guard cells found)))
    (Reads.lit g.nextVar _) above rfl (by rw [len]; omega)]
  have represented : wordsAt (storedAt m.memory 0 (ι.ty.encode v)) 0 vs.length =
      ι.ty.encode v := by
    have read := wordsAt_storedAt m.memory 0 (ι.ty.encode v) 0 vs.length (by omega)
    simpa only [Nat.mul_zero, Nat.zero_add, List.drop_zero, List.take_of_length_le
      (show (ι.ty.encode v).length ≤ vs.length by omega)] using read
  rw [represented]
  have kept : Retains S.floor m { m with memory := storedAt m.memory 0 (ι.ty.encode v) } :=
    Retains.scratch (fun i hi => (storedAt_outside _ _ _ _ (.inr (by
      have := S.scratch_le_floor; omega))).symm) rfl
  refine runs v bound _ st _ (Env.cons ?_ (kept.env (env.bind below above _)))
    (heap.machine rfl) (world.machine rfl rfl rfl rfl rfl) (pre.2 _ _ source) (scope.later kept)
  exact rep_bind List.nodup_range' (length.trans len.symm) (Codec.leaves_encode ι.ty fixed tags v)

end Setting
end Omegyu.Compile.Sim
