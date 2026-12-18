import Omegyu.Compile.Law.Lower.Allocate
import Omegyu.Compile.Law.Lower.Literal
import Omegyu.Compile.Law.Lower.Dynamic

/-!
# Byte and string literals

A literal uses the same counted buffer as a vector, with the number of
bytes in the header and the last word padded with zeros.

The common buffer stores are proved in `Setting.initialize_buffer`.
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- The literal payload contains the packed words of the source bytes. -/
theorem Text.literal {m m' : Ir.Machine} {c : Ir.Context} {lo : Nat} {ρ : Ir.Vars}
    (x : List UInt8) (low : lo ≤ m.heap) (grown : Codec.Grown m m')
    (top : m'.heap = m.heap + (32 + 32 * ((Bytes.pack x).map Ir.Expr.lit).length))
    (header : m'.memory.loadWord m.heap = BitVec.ofNat 256 x.length)
    (words : wordsAt m'.memory (m.heap + 32) ((Bytes.pack x).map Ir.Expr.lit).length =
      ((Bytes.pack x).map Ir.Expr.lit).map (·.eval c ρ)) :
    Text m'.memory lo m'.heap m.heap x := by
  simp only [List.length_map, Bytes.length_pack] at top
  refine ⟨low, by omega, grown.high, header, ?_⟩
  simpa [Function.comp_def, Ir.Expr.eval] using words

/-- Text literals build a fresh byte buffer of exactly the packed length. -/
theorem builds_text (c : Ir.Context) (lo : Nat) (v : List UInt8) :
    Builds c lo (text v) (Literal lo .bytes v) := by
  intro post use g pre stable heap oom cont
  let ws := (Bytes.pack v).map Ir.Expr.lit
  let n := 32 + 32 * ws.length
  unfold text buffer needsSpace
  refine Sat.ite' (fun small => ?_) (fun over =>
    Sat.pure' fun _ _ _ => oom _ _ (Nat.lt_of_not_ge over))
  have fits : n < 2 ^ 64 := Nat.lt_succ_of_le small
  refine Codec.allocate_does (c := c) (post := post) _ n lo _ g pre stable (Codec.Reads.lit _)
    (fun s m h => ⟨rfl, by unfold n; omega, by omega, heap s m h⟩)
    (fun _ _ _ exceeds g => oom g _ exceeds) fun p g₁ le rp => ?_
  refine Sat.bind ((cont [p] g₁ le rp).mono fun k _ does => Sat.pure' ?_)
  rintro s m₁ ⟨m, hp, bound, after, mem, ptr, top⟩
  have same : m₁ = { m with heap := m.heap + n } := after.rest.trans (by rw [mem, top])
  obtain ⟨m', run, grown, end_, header, payload⟩ := Setting.initialize_buffer (s := s)
    v.length p ws k bound ptr (top ▸ after.high)
  rw [same, run]
  refine does s m' ⟨m, hp, grown, BitVec.ofNat 256 m.heap, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, ptr]
  · rw [Codec.toNat_lit (by have := bound.high; omega)]
    exact Text.literal v bound.low grown end_ header payload

end Omegyu.Compile.Sim
