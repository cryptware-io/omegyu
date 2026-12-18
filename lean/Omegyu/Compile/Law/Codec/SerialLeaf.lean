import Omegyu.Compile.Law.Codec.SerialSequence
import Omegyu.Compile.Law.Codec.PutArray

/-!
# Serialization from a pointer

Strings and arrays start with a header. Its word supplies either a byte
length or an element count. A contiguous payload needs only one copy,
starting at the header for keys and after it for event topics.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

abbrev ResidentAt := Ir.Memory → Nat → Nat → Nat → Prop

abbrev HeaderWriter :=
  Ir.Expr → Ir.Expr → Ir.Expr → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code

def HeaderLaw (write : HeaderWriter) (held : ResidentAt) (N : Nat) (out : List U256) : Prop :=
  ∀ ⦃c : Ir.Context⦄ ⦃post : Lowering → Ir.Outcome → Prop⦄ (p to n : Ir.Expr)
    (P B lo : Nat) (use : Ir.Expr → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop),
    Stable g.nextVar pre → Sim.Reads g.nextVar [p] → Sim.Reads g.nextVar [to] →
    Sim.Reads g.nextVar [n] →
    (∀ s m, pre s m → p.eval c s.vars = BitVec.ofNat 256 P ∧
      to.eval c s.vars = BitVec.ofNat 256 B ∧ n.eval c s.vars = BitVec.ofNat 256 N ∧
      held m.memory lo m.heap P ∧ (∀ cell, c.cells = some cell → cell.hi ≤ lo) ∧
      lo ≤ m.heap ∧ m.heap < 2 ^ 64 ∧ m.heap ≤ B ∧ B + 32 * out.length < 2 ^ 256) →
    (∀ stop g₁, g.Le g₁ → Sim.Reads g₁.nextVar [stop] →
      Sat (use stop) g₁ fun k g₂ => Does c k (Serialized c pre B out stop) (post g₂)) →
    Sat (write p to n use) g fun code g' => Does c code pre (post g')

theorem header_writes {held : ResidentAt} {write : HeaderWriter} {N : Nat} {out : List U256}
    (what : String) (header : ∀ M lo heap P, held M lo heap P →
      lo ≤ P ∧ M.loadWord P = BitVec.ofNat 256 N)
    (law : HeaderLaw write held N out) :
    Writes (fun ws to use => do
      let p ← oneWord what ws
      named p fun p => named to fun to => do
        let count ← freshVar
        let body ← write p to (.var count) use
        return .mload count p body)
      (fun M lo heap ls => ∃ p : U256, ls = [p] ∧ held M lo heap p.toNat) out := by
  intro c post ws to ls B lo use g pre stable reads dest eval cont
  let P := (ls.headD 0).toNat
  refine Sat.bind (oneWord_sat fun x eq => ?_)
  subst ws
  refine named_does stable reads fun p g₁ le₁ rp => ?_
  let input (s : Ir.Scope) (m : Ir.Machine) := pre s m ∧ p.eval c s.vars = x.eval c s.vars
  have st₁ : Stable g₁.nextVar input := by
    rintro s m v w le ⟨hp, eq⟩
    exact ⟨stable.mono le₁.vars s m v w le hp, by
      rw [eval_set_one rp _ _ le, eval_set_one (reads.mono le₁.vars) _ _ le, eq]⟩
  have src : ∀ s m, input s m → p.eval c s.vars = BitVec.ofNat 256 P ∧
      (p.eval c s.vars).toNat = P ∧ held m.memory lo m.heap P := by
    rintro s m ⟨hp, pos⟩
    obtain ⟨_, vals, ⟨ptr, eq, h⟩, _⟩ := eval s m hp
    simp only [List.map_cons, List.map_nil, eq, List.cons.injEq, and_true] at vals
    unfold P
    rw [pos, vals, eq]
    exact ⟨by simp, rfl, h⟩
  refine named_does st₁ (dest.mono le₁.vars) fun t g₂ le₂ rt => ?_
  let ready (s : Ir.Scope) (m : Ir.Machine) := input s m ∧ t.eval c s.vars = to.eval c s.vars
  have st₂ : Stable g₂.nextVar ready := by
    rintro s m v w le ⟨h, eq⟩
    exact ⟨st₁.mono le₂.vars s m v w le h, by
      rw [eval_set_one rt _ _ le, eval_set_one (dest.mono (le₁.trans le₂).vars) _ _ le, eq]⟩
  let loaded (s : Ir.Scope) (m : Ir.Machine) := ready s m ∧
    (Ir.Expr.var g₂.nextVar).eval c s.vars = BitVec.ofNat 256 N
  refine Sat.bind (Sat.freshVar_le fun g₃ le₃ next => ?_)
  have rn : Sim.Reads g₃.nextVar [.var g₂.nextVar] := Reads.var (by rw [next]; omega)
  refine Sat.bind ((law p t _ P B lo use g₃ loaded
    (Stable.and (st₂.mono le₃.vars) (Stable.eval rn _))
    (rp.mono (le₂.trans le₃).vars) (rt.mono le₃.vars) rn ?_ ?_).mono
      fun _ _ d => Sat.pure' (does_mload _ P (Nat.le_refl _) st₂ ?_ (d.weaken ?_)))
  · rintro s m ⟨⟨h, pos⟩, size⟩
    obtain ⟨at_, _, _, rest⟩ := eval s m h.1
    obtain ⟨hp, _, valid⟩ := src s m h
    exact ⟨hp, pos.trans at_, size, valid, rest⟩
  · intro stop g₄ le₄ r
    exact (cont stop g₄ (le₁.trans (le₂.trans (le₃.trans le₄))) r).mono
      fun _ _ d => d.weaken fun _ _ ⟨m₀, h, rest⟩ => ⟨m₀, h.1.1.1, rest⟩
  · rintro s m ⟨h, _⟩
    obtain ⟨_, at_, valid⟩ := src s m h
    exact ⟨at_, fun cell hc =>
      Nat.le_trans ((eval s m h.1).2.2.2.1 cell hc) (header _ _ _ _ valid).1⟩
  · rintro s m ⟨h, count⟩
    exact ⟨h, count.trans (header _ _ _ _ (src s m h.1).2.2).2⟩

theorem copy_serial {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop}
    {src to size : Ir.Expr} {pre : Ir.Scope → Ir.Machine → Prop} {g : Lowering}
    {use : Ir.Expr → LowerM Ir.Code} (P B : Nat) (out : List U256)
    (stable : Stable g.nextVar pre) (dest : Sim.Reads g.nextVar [to])
    (reads : Sim.Reads g.nextVar [size])
    (eval : ∀ s m, pre s m → (src.eval c s.vars).toNat = P ∧
      to.eval c s.vars = BitVec.ofNat 256 B ∧
      size.eval c s.vars = BitVec.ofNat 256 (32 * out.length) ∧
      wordsAt m.memory P out.length = out ∧
      (∀ cell, c.cells = some cell → cell.hi ≤ P ∧ cell.hi ≤ B) ∧ B + 32 * out.length < 2 ^ 256)
    (cont : ∀ stop g₁, g.Le g₁ → Sim.Reads g₁.nextVar [stop] →
      Sat (use stop) g₁ fun k g₂ => Does c k (Serialized c pre B out stop) (post g₂)) :
    Sat (named size fun n => do
      return .mcopy to src n (← named (.bin .add to n) use)) g
      fun code g' => Does c code pre (post g') := by
  refine named_does stable reads fun n g₁ le₁ rn => ?_
  let moved (s : Ir.Scope) (m : Ir.Machine) :=
    ∃ m₀, (pre s m₀ ∧ n.eval c s.vars = size.eval c s.vars) ∧
      m = { m₀ with memory := m₀.memory.write B (m₀.memory.read P (32 * out.length)) }
  have kept : Stable g₁.nextVar moved := by
    rintro s m v w le ⟨m₀, ⟨hp, eq⟩, same⟩
    exact ⟨m₀, ⟨stable.mono le₁.vars s m₀ v w le hp, by
      rw [eval_set_one rn _ _ le, eval_set_one (reads.mono le₁.vars) _ _ le, eq]⟩, same⟩
  refine Sat.bind ((named_does kept (Reads.bin.mpr ⟨dest.mono le₁.vars, rn⟩)
    fun stop g₂ le₂ r => (cont stop g₂ (le₁.trans le₂) r).mono fun _ _ d =>
      d.weaken ?_).mono fun _ _ d => Sat.pure' (does_mcopy B P _ ?_ d))
  · rintro s m ⟨hp, eq⟩
    obtain ⟨atP, atB, count, _, clear, fit⟩ := eval s m hp
    exact ⟨by rw [atB, toNat_ofNat_lt (by omega)], atP,
      by rw [eq, count, toNat_ofNat_lt (by omega)],
      fun cell h => (clear cell h).2, fun cell h => (clear cell h).1⟩
  · rintro s m ⟨⟨m₀, ⟨hp, eq⟩, rfl⟩, pos⟩
    obtain ⟨_, at_, count, words, _⟩ := eval s m₀ hp
    refine ⟨m₀, hp, ?_, ?_, ?_⟩
    · have w := Wrote.write m₀ B (m₀.memory.read P (32 * out.length))
      rw [Ir.Memory.size_read] at w
      exact w
    · exact (wordsAt_copy _ _ _ _ _ (Nat.le_refl _)).trans words
    · rw [pos]
      change to.eval c s.vars + n.eval c s.vars = _
      rw [at_, eq, count, ← BitVec.ofNat_add]

theorem text_serial (counted : Bool) (x : List UInt8) :
    Writes (serial counted .bytes) (fun M lo heap => Leaves M lo heap .bytes x)
      (if counted then BitVec.ofNat 256 x.length :: Bytes.pack x else Bytes.pack x) := by
  let body : HeaderWriter := fun p to n use =>
    if counted then
      named (span n) fun size => do
        return .mcopy to p size (← named (.bin .add to size) use)
    else
      named (ceil32 n) fun size => do
        return .mcopy to (plus p 32) size (← named (.bin .add to size) use)
  have same : serial counted .bytes = (fun ws to use => do
      let p ← oneWord "a byte string" ws
      named p fun p => named to fun to => do
        let count ← freshVar
        let code ← body p to (.var count) use
        return .mload count p code) := by
    cases counted <;> simp only [serial, body, Bool.false_eq_true, ↓reduceIte]
  rw [same]
  refine header_writes (held := fun M lo heap P => Text M lo heap P x) (write := body)
    (out := if counted then BitVec.ofNat 256 x.length :: Bytes.pack x else Bytes.pack x)
    (N := x.length) "a byte string" (fun _ _ _ _ h => ⟨h.1, h.2.2.2.1⟩) ?_
  intro c post p to n P B lo use g pre stable _ dest rn eval cont
  unfold body
  split
  · next on =>
    rw [ite_eq_left on] at eval cont
    refine copy_serial P B _ stable dest (Reads.span rn) ?_ cont
    intro s m hp
    obtain ⟨base, pos, len, text, clear, _, high, above, fit⟩ := eval s m hp
    have low := text.1
    have top := text.2.1
    simp only [List.length_cons, Bytes.length_pack] at fit ⊢
    refine ⟨by rw [base, toNat_ofNat_lt (by omega)], pos, ?_, wordsAt_text text,
      fun cell h => by have := clear cell h; omega, fit⟩
    rw [span_eval _ _ _ _ len (by omega), Nat.mul_succ]
  · next off =>
    rw [ite_eq_right off] at eval cont
    refine copy_serial (P + 32) B _ stable dest (Reads.ceil rn) ?_ cont
    intro s m hp
    obtain ⟨base, pos, len, text, clear, _, high, above, fit⟩ := eval s m hp
    have low := text.1
    have top := text.2.1
    simp only [Bytes.length_pack] at fit ⊢
    exact ⟨by rw [eval_plus, base, ← BitVec.ofNat_add, toNat_ofNat_lt (by omega)],
      pos, ceil32_eval _ _ _ _ len (by omega), text.2.2.2.2,
      fun cell h => by have := clear cell h; omega, fit⟩

/-- An empty array can have an arbitrarily wide stride. Its copy size
is still zero, even if the compiler uses a shift for the product. -/
theorem times_bounded_product (c : Ir.Context) (ρ : Ir.Vars) (e : Ir.Expr) (k N : Nat)
    (at_ : e.eval c ρ = BitVec.ofNat 256 N) (fits : N * k < 2 ^ 256) :
    (times e k).eval c ρ = BitVec.ofNat 256 (N * k) := by
  by_cases n : N = 0
  · subst N
    unfold times
    repeat
      first | split | simp [Ir.Expr.eval, Ir.Op2.eval, lit, at_]
  by_cases z : k = 0
  · subst k
    simp [times, lit, Ir.Expr.eval]
  exact times_eval c ρ e k N at_ (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) fits)
    (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) fits) fits

/-- The array behind the pointer in `Leaves`. -/
def ArrayAt (a : Ty) (xs : List a.denote) : ResidentAt := fun M lo heap P =>
  lo ≤ P ∧ P + 32 + 32 * a.size * xs.length ≤ heap ∧ heap < 2 ^ 64 ∧
  (M.loadWord P).toNat = xs.length ∧
  ∀ i (lt : i < xs.length), Leaves M lo heap a xs[i] (wordsAt M (P + 32 + 32 * a.size * i) a.size)

theorem ArrayAt.header {a : Ty} {xs : List a.denote} {M : Ir.Memory} {lo heap P : Nat}
    (h : ArrayAt a xs M lo heap P) : M.loadWord P = BitVec.ofNat 256 xs.length := by
  rw [← h.2.2.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ArrayAt.static {a : Ty} {xs : List a.denote} {M : Ir.Memory} {lo heap P : Nat}
    (h : ArrayAt a xs M lo heap P) (fixed : a.dynamic = false) :
    wordsAt M (P + 32) (xs.length * a.size) = xs.flatMap a.encode := by
  have same := wordsAt_flatten M a.size (xs.map a.encode) (P + 32) fun i lt => ?_
  · simpa [List.flatMap_def] using same
  · rw [List.getElem_map]
    simp only [List.length_map] at lt
    exact encode_of_leaves a fixed _ _ (h.2.2.2.2 i lt)

theorem array_static_serial {a : Ty} (fixed : a.dynamic = false)
    (counted : Bool) (xs : List a.denote) :
    HeaderLaw (fun p to n use =>
      named (plus (times n (32 * a.size)) (if counted then 32 else 0)) fun size => do
        return .mcopy to (if counted then p else plus p 32) size
          (← named (.bin .add to size) use))
      (ArrayAt a xs) xs.length
      (if counted then (Ty.array a).encode xs else (Ty.array a).inPlace xs) := by
  have len : (xs.flatMap a.encode).length = xs.length * a.size := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, Ty.length_encode a x fixed, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]
  intro c post p to n P B lo use g pre stable _ dest rn eval cont
  have prod (s m) (hp : pre s m) : (times n (32 * a.size)).eval c s.vars =
      BitVec.ofNat 256 (32 * (xs.length * a.size)) := by
    obtain ⟨_, _, val, h, _, _, high, _⟩ := eval s m hp
    have top := h.2.1
    rw [← Nat.mul_left_comm]
    exact times_bounded_product _ _ _ _ _ val (by rw [Nat.mul_comm xs.length]; omega)
  cases counted
  · simp only [Bool.false_eq_true, ↓reduceIte, Ty.inPlace, funext (inPlace_static a fixed)]
      at eval cont ⊢
    refine copy_serial (P + 32) B _ stable dest (Reads.plus (Reads.times rn _) _) ?_ cont
    intro s m hp
    obtain ⟨base, pos, _, h, clear, _, high, above, fit⟩ := eval s m hp
    have low := h.1
    have top := h.2.1
    rw [len] at fit ⊢
    exact ⟨by rw [eval_plus, base, ← BitVec.ofNat_add, toNat_ofNat_lt (by omega)], pos,
      by rw [eval_plus, prod s m hp, ← BitVec.ofNat_add, Nat.add_zero],
      h.static fixed, fun cell hc => by have := clear cell hc; omega, fit⟩
  · simp only [↓reduceIte, Ty.encode] at eval cont ⊢
    refine copy_serial P B _ stable dest (Reads.plus (Reads.times rn _) _) ?_ cont
    intro s m hp
    obtain ⟨base, pos, _, h, clear, _, high, above, fit⟩ := eval s m hp
    have low := h.1
    have top := h.2.1
    rw [List.length_cons, len] at fit ⊢
    exact ⟨by rw [base, toNat_ofNat_lt (by omega)], pos,
      by rw [eval_plus, prod s m hp, ← BitVec.ofNat_add, Nat.mul_succ],
      by rw [wordsAt_succ, h.header, h.static fixed],
      fun cell hc => by have := clear cell hc; omega, fit⟩

end Omegyu.Compile.Codec
