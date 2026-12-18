import Omegyu.Compile.Law.Lower.Text

/-!
# Concatenating two byte strings

The operands may overlap. Both are below the old heap, so neither copy
changes its source or the other source. The word zeroed at the end of
the payload supplies padding, including when the input memory was dirty.

Isolated changes to `binOp .concat` rejected by `concat_sat`:

| Change | Rejected at |
|---|---|
| Read the first length twice | `Runs.withLength` |
| Use nonzero padding or copy the first operand twice | `joinBytes_sat` |
| Offset the second copy by its own length | `joinBytes_sat` |
| Omit the rounding from the allocation | `joinBytes_sat` |

The unchanged copy checks.
-/

namespace Omegyu.Compile.Sim

open LowerM

theorem Text.bytes {M : Ir.Memory} {lo heap p : Nat} {v : List UInt8}
    (h : Text M lo heap p v) : M.read (p + 32) v.length = ⟨v.toArray⟩ := by
  have eq := h.read
  have := h.2.1
  have := h.2.2.1
  rwa [h.2.2.2.1, Codec.toNat_lit (by omega)] at eq

/-- Install a payload after the length, with a zero word at its end. -/
def filledText (m : Ir.Machine) (v : List UInt8) : Ir.Machine :=
  let base := m.heap + 32
  let header := m.memory.storeWord m.heap (BitVec.ofNat 256 v.length)
  let padded := header.storeWord (base + v.length) 0
  { m with
    heap := m.heap + (32 * Codec.chunks v.length + 32)
    memory := padded.write base ⟨v.toArray⟩ }

theorem filledText_ok {m : Ir.Machine} {lo : Nat} (v : List UInt8)
    (low : lo ≤ m.heap) (fits : m.heap + (32 * Codec.chunks v.length + 32) < 2 ^ 64) :
    Codec.Grown m (filledText m v) ∧
    Text (filledText m v).memory lo (filledText m v).heap m.heap v := by
  let base := m.heap + 32
  let header := m.memory.storeWord m.heap (BitVec.ofNat 256 v.length)
  let padded := header.storeWord (base + v.length) 0
  let data : ByteArray := ⟨v.toArray⟩
  let M := padded.write base data
  have size : data.size = v.length := by simp [data, ByteArray.size]
  have same : ∀ i < base, M i = header i := by
    intro i lt
    unfold M padded Ir.Memory.storeWord
    rw [Ir.Memory.write_apart _ (.inl lt), Ir.Memory.write_apart _ (.inl (by omega))]
  constructor
  · refine ⟨Nat.le_add_right _ _, fits, ?_, rfl⟩
    intro i lt
    change _ = M i
    rw [same i (by unfold base; omega)]
    exact (Ir.Memory.write_apart _ (.inl lt)).symm
  refine ⟨low, by simp [filledText, Codec.chunks, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm],
    fits, ?_, ?_⟩
  · exact (Codec.loadWord_agree (M := M) (M' := header)
      (fun i _ lt => same i lt)).trans (loadWord_storeWord_self _ _ _)
  · have read : M.read base v.length = data := by
      rw [← size]
      exact Ir.Memory.read_write_self _ _ _
    have bytes : Codec.bytesOf M base v.length = v := by
      have eq := congrArg (fun b : ByteArray => b.data.toList) read
      simp only [Ir.Memory.toList_read, data] at eq
      exact Eq.trans (by apply List.ext_getElem <;> simp [Codec.bytesOf]) eq
    have packed := (Codec.pack_iff M base v.length).mpr (by
      intro i le lt
      unfold M
      rw [Ir.Memory.write_apart _ (.inr (by omega))]
      unfold padded Ir.Memory.storeWord Ir.Memory.write
      rw [ite_eq_left (by rw [U256.size_toBytes]; omega)]
      have zero : (0 : U256).toBytes = ⟨Array.replicate 32 0⟩ := by decide +kernel
      have idx : base + i - (base + v.length) < 32 := by omega
      rw [zero]
      simp [Array.getD_eq_getD_getElem?, idx])
    rw [bytes, ← show M.loadWord = Codec.wordOf M from funext (Codec.loadWord_wordOf M)] at packed
    exact packed.symm

/-- The two memory copies implement a single payload write. -/
theorem fill_runs {m : Ir.Machine} {c : Ir.Context} {s : Ir.Scope} {rest : Ir.Code}
    {p total first second x y : Ir.Expr} {xs ys : List UInt8} {lo X Y : Nat}
    (left : Text m.memory lo m.heap X xs) (right : Text m.memory lo m.heap Y ys)
    (guarded : ∀ cl, c.cells = some cl → cl.hi ≤ lo)
    (atP : p.eval c s.vars = BitVec.ofNat 256 m.heap)
    (atX : (x.eval c s.vars).toNat = X) (atY : (y.eval c s.vars).toNat = Y)
    (atF : first.eval c s.vars = BitVec.ofNat 256 xs.length)
    (atS : second.eval c s.vars = BitVec.ofNat 256 ys.length)
    (atT : total.eval c s.vars = BitVec.ofNat 256 (xs.length + ys.length)) :
    let data := plus p 32
    let top := m.heap + (32 * Codec.chunks (xs ++ ys).length + 32)
    (Ir.Code.mstore p total
      (.mstore (.bin .add data total) (lit 0)
        (.mcopy data (plus x 32) first (.mcopy (.bin .add data first) (plus y 32) second rest)))).run
          c s {m with heap := top} =
      rest.run c s (filledText m (xs ++ ys)) := by
  have xEnd := left.2.1
  have yEnd := right.2.1
  have small := left.2.2.1
  have lowX := left.1
  have lowY := right.1
  let base := m.heap + 32
  let N := xs.length + ys.length
  have addr : (p.eval c s.vars).toNat = m.heap := by rw [atP, Codec.toNat_lit (by omega)]
  have data : ((plus p 32).eval c s.vars).toNat = base := by
    rw [Codec.eval_plus, BitVec.toNat_add, addr, Codec.toNat_lit (by decide),
      Nat.mod_eq_of_lt (by omega)]
  have posX : ((plus x 32).eval c s.vars).toNat = X + 32 := by
    rw [Codec.eval_plus, BitVec.toNat_add, atX, Codec.toNat_lit (by decide),
      Nat.mod_eq_of_lt (by omega)]
  have posY : ((plus y 32).eval c s.vars).toNat = Y + 32 := by
    rw [Codec.eval_plus, BitVec.toNat_add, atY, Codec.toNat_lit (by decide),
      Nat.mod_eq_of_lt (by omega)]
  have offset {e : Ir.Expr} {n : Nat} (atE : e.eval c s.vars = BitVec.ofNat 256 n) (le : n ≤ N) :
      ((Ir.Expr.bin .add (plus p 32) e).eval c s.vars).toNat = base + n := by
    change ((plus p 32).eval c s.vars + e.eval c s.vars).toNat = _
    unfold N at le
    rw [BitVec.toNat_add, data, atE, Codec.toNat_lit (by omega),
      Nat.mod_eq_of_lt (by unfold base; omega)]
  have safe (b : Nat) (ge : lo ≤ b) := fun cl h => Nat.le_trans (guarded cl h) ge
  have clear : lo ≤ base := by unfold base; omega
  let padded := (m.memory.storeWord m.heap (BitVec.ofNat 256 N)).storeWord (base + N) 0
  have old : ∀ i < m.heap, padded i = m.memory i := by
    intro i lt
    unfold padded Ir.Memory.storeWord
    rw [Ir.Memory.write_apart _ (.inl (by unfold base; omega)), Ir.Memory.write_apart _ (.inl lt)]
  let a : ByteArray := ⟨xs.toArray⟩
  let b : ByteArray := ⟨ys.toArray⟩
  have readX : padded.read (X + 32) xs.length = a :=
    (Ir.Memory.read_congr fun j lt => old _ (by omega)).trans left.bytes
  have readY : (padded.write base a).read (Y + 32) ys.length = b := by
    rw [Ir.Memory.read_write_apart _ (.inl (by unfold base; omega))]
    exact (Ir.Memory.read_congr fun j lt => old _ (by omega)).trans right.bytes
  have joined : (padded.write base a).write (base + xs.length) b =
      padded.write base ⟨(xs ++ ys).toArray⟩ := by
    have eq : a ++ b = ⟨(xs ++ ys).toArray⟩ := by
      apply ByteArray.ext_toList
      rw [toList_append]
    simpa only [show a.size = xs.length by simp [a, ByteArray.size], eq] using
      Ir.Memory.write_append padded base a b
  simp only [Ir.Code.run, addr, data, posX, posY, offset atT (Nat.le_refl _),
    offset atF (Nat.le_add_right _ _), atF, atS, atT, Codec.toNat_lit (by omega :
      xs.length < 2 ^ 256), Codec.toNat_lit (by omega : ys.length < 2 ^ 256),
    hit_above (safe m.heap (by omega)), hit_above (safe base clear),
    hit_above (safe (base + (xs.length + ys.length)) (by omega)),
    hit_above (safe (base + xs.length) (by omega)),
    hit_above (safe (X + 32) (by omega)), hit_above (safe (Y + 32) (by omega)),
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  change rest.run c s { m with
    heap := m.heap + (32 * Codec.chunks (xs ++ ys).length + 32)
    memory := (padded.write base (padded.read (X + 32) xs.length)).write (base + xs.length)
      ((padded.write base (padded.read (X + 32) xs.length)).read (Y + 32) ys.length) } = _
  rw [readX, readY, joined]
  simp only [filledText, List.length_append]
  rfl

namespace Setting

variable {S : Setting} {Γ : Pairs Ty.denote Words} {g : Lowering} {use : Use}

/-- A string in the environment supplies its pointer and its memory range. -/
theorem text_at {ρ : Ir.Vars} {m : Ir.Machine} {p : Ir.Expr} {x : List UInt8}
    (env : Env S.c Γ ρ m S.floor) (mem : ⟨.bytes, x, [p]⟩ ∈ Γ) :
    Text m.memory S.floor m.heap (p.eval S.c ρ).toNat x := by
  have rep : Rep S.c ρ m S.floor .bytes x [p] := env _ mem
  obtain ⟨u, eq, text⟩ := rep
  have ptr : p.eval S.c ρ = u := (List.cons.inj eq).1
  rw [ptr]
  exact text

/-- Bind the length of a byte string in a fresh variable. -/
theorem Runs.withLength {p : Ir.Expr} {x : List UInt8} {v : Ir.Var}
    {P : State → Prop} {R : State → Except Failure (S.β × State)}
    {code : Ir.Code} {scratch : Nat} (mem : ⟨.bytes, x, [p]⟩ ∈ Γ) (below : Below Γ v)
    (runs : S.Runs (⟨.u256, BitVec.ofNat 256 x.length, [.var v]⟩ :: Γ) scratch code P R) :
    S.Runs Γ scratch (.mload v p code) P R := by
  intro bound s st m env heap world hold active
  have text := text_at env mem
  have clear := fun cl h => Nat.le_trans (S.cells_le_floor cl h) text.1
  simp only [Ir.Code.run, hit_above clear, Bool.false_eq_true, ↓reduceIte]
  refine runs bound _ st m ((env.set below (Nat.le_refl _) _).known rfl ?_)
    heap world hold active
  simp [Ir.Expr.eval, Ir.Vars.set, text.2.2.2.1, wordOf_u256]

/-- Concatenation allocates space for the combined payload. If it fits,
the pointer given to the caller represents exactly the list append. -/
theorem joinBytes_sat {x y first second total : Ir.Expr} {xs ys : List UInt8}
    (mx : ⟨.bytes, xs, [x]⟩ ∈ Γ) (my : ⟨.bytes, ys, [y]⟩ ∈ Γ)
    (mf : ⟨.u256, BitVec.ofNat 256 xs.length, [first]⟩ ∈ Γ)
    (ms : ⟨.u256, BitVec.ofNat 256 ys.length, [second]⟩ ∈ Γ)
    (mt : ⟨.u256, BitVec.ofNat 256 (xs.length + ys.length), [total]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {P : Ty.bytes.denote → State → Prop}
    {K : Ty.bytes.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (allocate (Codec.span total) fun p => do
      let data := plus p 32
      return .mstore p total
        (.mstore (.bin .add data total) (lit 0)
          (.mcopy data (plus x 32) first
            (.mcopy (.bin .add data first) (plus y 32) second (← use [p]))))) g
      fun code g' => S.Runs Γ g'.scratch code (P (xs ++ ys)) (K (xs ++ ys)) := by
  have reads : Reads g.nextVar [total] := below _ mt
  refine allocate_sat (n := 32 * Codec.chunks (xs ++ ys).length + 32)
    below (Codec.Reads.span reads) ?_ fun p g₁ le rp => ?_
  · intro s m env heap
    have hx := (text_at env mx).2.1
    have hy := (text_at env my).2.1
    have high := heap.high
    rw [List.length_append]
    exact ⟨Codec.span_eval _ _ _ _ ((env.word rfl mt).trans (wordOf_u256 _)) (by omega),
      by omega, by unfold Codec.chunks; omega⟩
  refine Sat.bind ((ok _ g₁ le rp).mono fun code _ runs => Sat.pure' ?_)
  intro bound s st m env heap world hold active ptr high
  rw [fill_runs (text_at env mx) (text_at env my) S.cells_le_floor ptr rfl rfl
    ((env.word rfl mf).trans (wordOf_u256 _)) ((env.word rfl ms).trans (wordOf_u256 _))
    ((env.word rfl mt).trans (wordOf_u256 _))]
  have ⟨grown, result⟩ := filledText_ok (xs ++ ys) heap.top.low high
  refine (runs (xs ++ ys)).fresh (s := s) bound env heap world hold active grown ?_
  refine ⟨_, rfl, ?_⟩
  simp only [ptr, Codec.toNat_lit (by have := heap.high; omega : m.heap < 2 ^ 256)]
  exact result

theorem concat_sat {x y : Ir.Expr} {xs ys : List UInt8}
    (mx : ⟨.bytes, xs, [x]⟩ ∈ Γ) (my : ⟨.bytes, ys, [y]⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {P : Ty.bytes.denote → State → Prop}
    {K : Ty.bytes.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (binOp .concat x y fun r => use [r]) g fun code g' => S.Runs Γ g'.scratch code
      (fun st => ∀ v, BinOp.concat.eval xs ys = .ok v → P v st)
      fun st => (BinOp.concat.eval xs ys).bind (K · st) := by
  simp only [binOp]
  refine named_sat (pre := []) (post := []) mx below fun a g₁ le₁ below₁ => ?_
  refine named_sat (pre := []) (post := []) (List.mem_cons_of_mem _ my) below₁
    fun b g₂ le₂ below₂ => ?_
  refine Sat.bind (Sat.freshVar_le fun g₃ le₃ next₃ =>
    Sat.bind (Sat.freshVar_le fun g₄ le₄ next₄ => Sat.bind ?_))
  let f := Ir.Expr.var g₂.nextVar
  let r := Ir.Expr.var g₃.nextVar
  let sum := Ir.Expr.bin .add f r
  let Γ₂ : Pairs Ty.denote Words := ⟨.bytes, ys, [b]⟩ :: ⟨.bytes, xs, [a]⟩ :: Γ
  let Γ₃ : Pairs Ty.denote Words := ⟨.u256, BitVec.ofNat 256 xs.length, [f]⟩ :: Γ₂
  let Γ₄ : Pairs Ty.denote Words := ⟨.u256, BitVec.ofNat 256 ys.length, [r]⟩ :: Γ₃
  let Γ₅ : Pairs Ty.denote Words :=
    ⟨.u256, BitVec.ofNat 256 (xs.length + ys.length), [sum]⟩ :: Γ₄
  have rf : Reads g₃.nextVar [f] := Reads.var (by rw [next₃]; omega)
  have rr : Reads g₄.nextVar [r] := Reads.var (by rw [next₄]; omega)
  have below₃ : Below Γ₃ g₃.nextVar := Below.cons rf (below₂.mono le₃.vars)
  have below₄ : Below Γ₄ g₄.nextVar := Below.cons rr (below₃.mono le₄.vars)
  have all : Below Γ₅ g₄.nextVar := Below.cons (Reads.bin (rf.mono le₄.vars) rr) below₄
  refine (named_sat (S := S) (Γ := Γ₅) (σ := .u256)
    (v := BitVec.ofNat 256 (xs.length + ys.length)) (P := P (xs ++ ys)) (R := K (xs ++ ys))
    (pre := []) (post := []) List.mem_cons_self all
    (fun total g₅ le₅ below₅ => ?_)).mono fun _ _ runs => Sat.pure' ?_
  · have le := (((le₁.trans le₂).trans le₃).trans le₄).trans le₅
    refine joinBytes_sat (x := a) (y := b) (first := f) (second := r)
      (total := total) (xs := xs) (ys := ys) ?_ ?_ ?_ ?_ ?_ below₅ ((ok.mono le).weaken ?_)
    all_goals simp [Γ₅, Γ₄, Γ₃, Γ₂]
    intro p mem
    simp [mem]
  · refine Runs.withLength (x := xs) (List.mem_cons_of_mem _ List.mem_cons_self) below₂ ?_
    refine Runs.withLength (x := ys) (List.mem_cons_of_mem _ List.mem_cons_self) below₃ ?_
    refine (runs.weaken (Γ := Γ₄) ?_).conv (fun _ hold => hold _ rfl) (fun _ _ => rfl)
    intro ρ m env
    have atF : f.eval S.c ρ = BitVec.ofNat 256 xs.length :=
      (env.word rfl (List.mem_cons_of_mem _ List.mem_cons_self)).trans (wordOf_u256 _)
    have atR : r.eval S.c ρ = BitVec.ofNat 256 ys.length :=
      (env.word rfl List.mem_cons_self).trans (wordOf_u256 _)
    refine env.known rfl ?_
    rw [wordOf_u256]
    change f.eval S.c ρ + r.eval S.c ρ = _
    rw [atF, atR, BitVec.ofNat_add]

end Setting

end Omegyu.Compile.Sim
