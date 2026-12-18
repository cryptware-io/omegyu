import Omegyu.Compile.Law.Lower.Concat
import Omegyu.Compile.Law.Lower.Ops
import Omegyu.Logic.BigEndian

/-!
# Exact-width integer encodings and checked byte string reads

The original definitions checked. Substituting zero for either conversion
failed its respective proof. Shifting right or writing a fixed length of 32
failed `packBE_sat`. Rounding the count up by an extra byte, using a stride
of 16 or changing the panic code failed `chunk_sat`. Marking the read total
failed `BinOp.eval_total` in `Logic.Total`.
-/

namespace Omegyu.Compile.Sim.Setting

open LowerM

variable {S : Setting} {Γ : Pairs Ty.denote Words} {g : Lowering} {use : Use}

private theorem unalign (n : Fin 33) (x : BitVec (8 * n.val)) :
    (x.setWidth 256 <<< (256 - 8 * n.val)) >>> (256 - 8 * n.val) = x.setWidth 256 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, Nat.add_sub_cancel_left]
  by_cases inside : i < 8 * n.val
  · simp [show 256 - 8 * n.val + i < 256 by omega, inside]
  · simp [show ¬256 - 8 * n.val + i < 256 by omega, BitVec.getLsbD_of_ge x i (by omega)]

theorem fixedToUint_sat {n : Fin 33} {u : (Ty.fixed n).denote} {xs : List Ir.Expr}
    (mx : ⟨.fixed n, u, xs⟩ ∈ Γ) (below : Below Γ g.nextVar)
    {P : (Ty.uint (Ty.fixedBits n)).denote → State → Prop}
    {K : (Ty.uint (Ty.fixedBits n)).denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (unOp (.fixedToUint n rfl) xs use) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (UnOp.fixedToUint n rfl).eval u = .ok v → P v st)
        fun st => ((UnOp.fixedToUint n rfl).eval u).bind (K · st) := by
  simp only [unOp]
  refine Sat.bind (oneWord_sat fun x hx => ?_)
  subst hx
  refine (ok.apply (Reads.bin (Reads.lit _ _) (below _ mx)) (v := u) ?_).mono fun _ _ runs =>
    runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
  intro ρ m env
  have rep := env _ mx
  simp only [Rep, Leaves, Ty.encode, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at rep ⊢
  simp only [Ir.Expr.eval, Ir.Op2.eval, rep, Codec.toNat_lit (by omega :
    256 - 8 * n.val < 2 ^ 256)]
  exact unalign n u

theorem uintToFixed_sat {n : Fin 33} {u : (Ty.uint (Ty.fixedBits n)).denote}
    {xs : List Ir.Expr} (mx : ⟨.uint (Ty.fixedBits n), u, xs⟩ ∈ Γ) (below : Below Γ g.nextVar)
    {P : (Ty.fixed n).denote → State → Prop}
    {K : (Ty.fixed n).denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (unOp (.uintToFixed n rfl) xs use) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ v, (UnOp.uintToFixed n rfl).eval u = .ok v → P v st)
        fun st => ((UnOp.uintToFixed n rfl).eval u).bind (K · st) := by
  simp only [unOp]
  refine Sat.bind (oneWord_sat fun x hx => ?_)
  subst hx
  refine (ok.apply (Reads.bin (Reads.lit _ _) (below _ mx)) (v := u) ?_).mono fun _ _ runs =>
    runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
  intro ρ m env
  have rep := env _ mx
  simp only [Rep, Leaves, Ty.encode, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at rep ⊢
  simp only [Ir.Expr.eval, Ir.Op2.eval, rep, Codec.toNat_lit (by omega :
    256 - 8 * n.val < 2 ^ 256)]
  split
  · rfl
  · exact (BitVec.shiftLeft_eq_zero (by omega)).symm

theorem packBE_sat {n : Fin 257} (whole : n.val % 8 = 0) {u : BitVec n.val}
    {xs : List Ir.Expr} (mx : ⟨.uint n, u, xs⟩ ∈ Γ) (below : Below Γ g.nextVar)
    {P : Ty.bytes.denote → State → Prop}
    {K : Ty.bytes.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (unOp (.packBE whole) xs use) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (UnOp.packBE whole).eval u = .ok v → P v st)
        fun st => ((UnOp.packBE whole).eval u).bind (K · st) := by
  simp only [unOp]
  refine Sat.bind (oneWord_sat fun x hx => ?_)
  subst hx
  split
  · next zero =>
    refine (buffer_sat (x := Bytes.bigEndian u whole) _ below ok ?_).mono fun _ _ runs =>
      runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
    intro ρ m m' env heap grown top header payload
    have empty : Bytes.bigEndian u whole = [] := List.eq_nil_of_length_eq_zero (by simp [zero])
    refine ⟨_, rfl, ?_⟩
    rw [Codec.toNat_lit (by have := heap.high; omega), empty]
    exact ⟨heap.top.low, by simpa using Nat.le_of_eq top.symm, grown.high, header, payload⟩
  · next pos =>
    refine (buffer_sat (x := Bytes.bigEndian u whole) _ below ok ?_).mono fun _ _ runs =>
      runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
    intro ρ m m' env heap grown top header payload
    refine ⟨_, rfl, ?_⟩
    rw [Codec.toNat_lit (by have := heap.high; omega)]
    have count : (n.val / 8 + 31) / 32 = 1 := by omega
    refine ⟨heap.top.low, ?_, grown.high, ?_, ?_⟩
    · rw [Bytes.length_bigEndian, count]
      simpa using Nat.le_of_eq top.symm
    · rwa [Bytes.length_bigEndian]
    · rw [Bytes.length_bigEndian, count, Bytes.pack_bigEndian u whole pos]
      have atX := env.word rfl mx
      simpa only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, Ir.Expr.eval,
        Ir.Op2.eval, lit, Codec.toNat_lit (show 256 - n.val < 2 ^ 256 by omega),
        ite_eq_left (show 256 - n.val < 256 by omega), atX, wordOf_uint] using payload

theorem chunk_sat {p i : Ir.Expr} {xs : List UInt8} {j : U256}
    (mp : ⟨.bytes, xs, [p]⟩ ∈ Γ) (mi : ⟨.u256, j, [i]⟩ ∈ Γ) (below : Below Γ g.nextVar)
    {P : Ty.u256.denote → State → Prop}
    {K : Ty.u256.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (binOp .chunk p i fun r => use [r]) g fun code g' => S.Runs Γ g'.scratch code
      (fun st => ∀ v, BinOp.chunk.eval xs j = .ok v → P v st)
      fun st => (BinOp.chunk.eval xs j).bind (K · st) := by
  simp only [binOp]
  refine Sat.bind (Sat.freshVar_le fun g₁ le₁ _ =>
    Sat.bind (Sat.freshVar_le fun g₂ le₂ next₂ =>
      Sat.bind ((ok [.var g₁.nextVar] g₂ (le₁.trans le₂)
        (Reads.var (by rw [next₂]; exact Nat.lt_succ_self _))).mono fun code _ runs => Sat.pure' ?_)))
  apply Runs.withLength mp below
  intro bound s st m env heap world hold active
  have txt := text_at env.tail mp
  have low := txt.1
  have top := txt.2.1
  have high := heap.high
  have len := (env.word (τ := .u256) rfl List.mem_cons_self).trans (wordOf_u256 _)
  change s.vars g.nextVar = BitVec.ofNat 256 xs.length at len
  have idx := (env.tail.word rfl mi).trans (wordOf_u256 _)
  have test : (Ir.Expr.bin .lt i (.bin .div (plus (.var g.nextVar) 31) (lit 32))).eval
      S.c s.vars = Ir.ofBool (decide (j.toNat < (Bytes.pack xs).length)) := by
    simp only [Ir.Expr.eval, idx, Codec.eval_plus, len, Ir.Op2.eval, lit, Bytes.length_pack,
      ite_eq_right (show BitVec.ofNat 256 32 ≠ 0 by decide), BitVec.lt_def, BitVec.toNat_udiv,
      BitVec.toNat_add, Codec.toNat_lit (show xs.length < 2 ^ 256 by omega),
      Codec.toNat_lit (show 31 < 2 ^ 256 by decide), Codec.toNat_lit (show 32 < 2 ^ 256 by decide),
      Nat.mod_eq_of_lt (show xs.length + 31 < 2 ^ 256 by omega)]
  rw [Ir.Code.run, test]
  by_cases lt : j.toNat < (Bytes.pack xs).length
  · simp only [lt, decide_true, BinOp.eval, List.getElem?_eq_getElem lt]
    rw [ite_eq_left (by decide)]
    have h := lt
    rw [Bytes.length_pack] at h
    let k := (p.eval S.c s.vars).toNat + 32 + 32 * j.toNat
    have addr : ((Ir.Expr.bin .add (plus p 32) (.bin .mul (lit 32) i)).eval S.c s.vars).toNat =
        k := by
      rw [Ir.Expr.eval, Ir.Expr.eval, idx, Codec.eval_plus, Ir.Op2.eval, Ir.Op2.eval,
        BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, lit, Ir.Expr.eval, Codec.toNat_lit (by decide),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have clear := fun cl eq => Nat.le_trans (S.cells_le_floor cl eq) (show S.floor ≤ k by
      unfold k; omega)
    have found : m.memory.loadWord k = (Bytes.pack xs)[j.toNat] := by
      have eq := congrArg (fun ws : List U256 => ws[j.toNat]?) txt.2.2.2.2
      simpa [wordsAt, List.getElem?_eq_getElem lt, List.getElem?_range h, k] using eq
    simp only [Ir.Code.run, addr, hit_above clear, Bool.false_eq_true, ↓reduceIte, found]
    refine runs _ bound _ st m ?_ heap world (hold _ ?_) active
    · rw [← wordOf_u256 (Bytes.pack xs)[j.toNat]]
      exact env.tail.fresh (below.mono le₁.vars) rfl _
    · simp [BinOp.eval, List.getElem?_eq_getElem lt]; rfl
  · simp only [lt, decide_false, BinOp.eval, List.getElem?_eq_none (Nat.le_of_not_lt lt)]
    rw [ite_eq_right (by decide)]
    exact final_panic _ _

end Omegyu.Compile.Sim.Setting
