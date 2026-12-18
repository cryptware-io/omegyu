import Omegyu.Compile.Law.Codec.Basic

/-!
# Where encoded data is read from

`Model c src`: what a source of the codec reads.  `W a` is the word it
reads at the byte address `a`, for `a` from `start` and `a + 32` up to
`stop`, from where `inv` holds of the scope and the machine; `src.stop` is
`stop`.  The call data is one (`calldataModel`), its words those of
`Values.read`'s `bytesWords` (`dataWord`).  Memory holding a byte array
from an address is another (`memoryModel`), when its reads miss the
guarded cells.
-/

namespace Omegyu.Compile.Codec

open LowerM

/-- The word of bytes at an offset, zeros past their end: the word
`Values.read` reads there (`bytesWords`). -/
def dataWord (bytes : ByteArray) (a : Nat) : U256 :=
  U256.ofBytes (ByteArray.slicePadded bytes a 32)

theorem toList_padded (b : ByteArray) (a n : Nat) :
    (Ir.padded b a n).data.toList = (List.range n).map fun i => b.data.toList.getD (a + i) 0 := by
  apply List.ext_getElem (by simp [Ir.padded])
  intro i _ _
  simp [Ir.padded, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem padded_eq (b : ByteArray) (a n : Nat) : Ir.padded b a n = ByteArray.slicePadded b a n := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [toList_padded, toList_slicePadded]

/-- Past the end of the bytes, the word is zero. -/
theorem dataWord_past {b : ByteArray} {a : Nat} (past : b.size ≤ a) : dataWord b a = 0 := by
  rw [dataWord, U256.ofBytes_eq, toList_slicePadded]
  have zeros : ((List.range 32).map fun i => b.data.toList.getD (a + i) 0) =
      List.replicate 32 0 := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl
  rw [zeros]
  decide

/-- A word of the call data. -/
theorem calldataload_eval (c : Ir.Context) (ρ : Ir.Vars) (e : Ir.Expr) :
    (Ir.Expr.input .calldata e).eval c ρ = dataWord c.calldata (e.eval c ρ).toNat := by
  simp only [Ir.Expr.eval, Ir.Input.eval]
  split
  · next past => exact (dataWord_past past).symm
  · rw [padded_eq]; rfl

/-- What a source reads, from where `inv` holds: the word `W a` at each
byte address `a` from `start` with `a + 32` up to `stop`, and `stop` for
`src.stop`. -/
structure Model (c : Ir.Context) (src : Source) where
  W : Nat → U256
  start : Nat
  stop : Nat
  inv : Ir.Scope → Ir.Machine → Prop
  /-- `inv` and the source's expressions read variables below this. -/
  vars : Nat
  stable : Stable vars inv
  fits : ∀ s m, inv s m → stop < 2 ^ 64
  stopEval : ∀ s m, inv s m → src.stop.eval c s.vars = BitVec.ofNat 256 stop
  stopReads : Sim.Reads vars [src.stop]
  word : ∀ (offset : Ir.Expr) (a : Nat) (use : Ir.Expr → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop) (post : Lowering → Ir.Outcome → Prop),
    vars ≤ g.nextVar → Stable g.nextVar pre → Sim.Reads g.nextVar [offset] →
    (∀ s m, pre s m → inv s m ∧ offset.eval c s.vars = BitVec.ofNat 256 a ∧
      start ≤ a ∧ a + 32 ≤ stop) →
    (∀ e g₁, g.Le g₁ → Sim.Reads g₁.nextVar [e] →
      Sat (use e) g₁ fun k g₂ =>
        Does c k (fun s m => pre s m ∧ e.eval c s.vars = W a) (post g₂)) →
    Sat (src.word offset use) g fun code g' => Does c code pre (post g')

/-- The call data, read where `Values.read` reads it, when it has fewer
than `2 ^ 64` bytes. -/
def calldataModel (c : Ir.Context) : Model c calldata where
  W := dataWord c.calldata
  start := 0
  stop := c.calldata.size
  inv _ _ := c.calldata.size < 2 ^ 64
  vars := 0
  stable := Stable.const _
  fits _ _ small := small
  stopEval _ _ _ := rfl
  stopReads := by
    intro e mem v free
    simp only [List.mem_singleton] at mem
    subst mem
    simp [calldata, Ir.Expr.free] at free
  word := by
    intro offset a use g pre post _ _ reads eval cont
    have reads' : Sim.Reads g.nextVar [.input .calldata offset] := by
      intro e mem v free
      simp only [List.mem_singleton] at mem
      subst mem
      exact reads offset List.mem_cons_self v free
    refine (cont _ g (.refl g) reads').mono fun k _ does s m h => does s m ⟨h, ?_⟩
    have ⟨small, at_, _, within⟩ := eval s m h
    rw [calldataload_eval, at_, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end Omegyu.Compile.Codec
