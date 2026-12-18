import Omegyu.Compile.Law.Lower.StoragePayload
import Omegyu.Compile.Law.Lower.CompoundIndex

/-!
# Writing a byte string to persistent or transient storage

The short path writes one slot. The long path writes the length header,
hashes its slot and copies every payload word. Both preserve live memory.
-/

namespace Omegyu.Compile.Sim.StorageHeader

open LowerM
open Codec (Does Stable)

structure Saved (S : Setting) (r : Region) (base : U256) (a : Image)
    (m m' : Ir.Machine) : Prop where
  written : a.Writes r base m m'
  top : m'.heap = m.heap
  same : ∀ i, S.floor ≤ i → m.memory i = m'.memory i

variable {S : Setting} {r : Region} {base : U256} {P : Nat} {bs : List UInt8}
  {slot p n : Ir.Expr} {g : Lowering} {pre : Ir.Scope → Ir.Machine → Prop}
  {post : Lowering → Ir.Outcome → Prop}

structure StoreInput (S : Setting) (r : Region) (base : U256) (P : Nat) (bs : List UInt8)
    (slot p : Ir.Expr) (s : Ir.Scope) (m : Ir.Machine) : Prop where
  key : slot.eval S.c s.vars = base
  ptr : p.eval S.c s.vars = BitVec.ofNat 256 P
  heap : Heap S.c S.lo m
  text : Text m.memory S.floor m.heap P bs
  room : 32 ≤ S.lo
  sep : (Image.text bs).Separated base

theorem short_store {s : Ir.Scope} {m : Ir.Machine}
    (input : StoreInput S r base P bs slot p s m)
    (len : n.eval S.c s.vars = BitVec.ofNat 256 bs.length) (short : bs.length < 32)
    {v : Ir.Var} (rs : Reads v [slot]) (rn : Reads v [n]) (j : Ir.Join) :
    ∃ m', Saved S r base (Image.text bs) m m' ∧
      (Ir.Code.mload v (plus p 32)
        (.sstore r slot (.bin .or
          (.bin .and (.var v) (.un .not (.bin .shr (.bin .shl (lit 3) n) (.un .not (lit 0)))))
          (.bin .shl (lit 1) n)) (.jump j []))).run S.c s m = s.joins j [] m' := by
  have low := input.text.1
  have top := input.text.2.1
  have high := input.heap.high
  have addr : ((plus p 32).eval S.c s.vars).toNat = P + 32 := by
    rw [Codec.eval_plus, input.ptr, ← BitVec.ofNat_add, Codec.toNat_lit (by omega)]
  have clear : ∀ cells, S.c.cells = some cells → cells.hi ≤ P + 32 :=
    fun cl h => Nat.le_trans (S.cells_le_floor cl h) (by omega)
  let word := m.memory.loadWord (P + 32)
  let ρ := s.vars.set v word
  have at_ : slot.eval S.c ρ = base := Stable.eval rs _ s m v word (Nat.le_refl _) input.key
  have size : n.eval S.c ρ = BitVec.ofNat 256 bs.length :=
    Stable.eval rn _ s m v word (Nat.le_refl _) len
  have data : 0 < bs.length → (Ir.Expr.var v).eval S.c ρ = Bytes.toWord bs := by
    intro pos
    simpa [Ir.Expr.eval, ρ, Ir.Vars.set, word] using text_word input.text pos
  refine ⟨m.put r base (Bytes.toWord bs ||| BitVec.ofNat 256 (2 * bs.length)), ?_, ?_⟩
  · rw [Image.text, ite_eq_left short]
    exact ⟨Image.Writes.one _ _ _ _, by cases r <;> rfl, by cases r <;> intros <;> rfl⟩
  · rw [Ir.Code.run, addr, hit_above clear]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [run_sstore, at_, short_write short size data]
    rfl

/-- The machine at the start of the long copy, after writing the header
and computing the base slot. -/
def prepared (m : Ir.Machine) (r : Region) (base : U256) (len : Nat) : Ir.Machine :=
  {m.put r base (BitVec.ofNat 256 (2 * len + 1)) with
    memory := m.memory.write 0 (wordBytes [base])}

theorem save_long {s : Ir.Scope} {m : Ir.Machine}
    (input : StoreInput S r base P bs slot p s m) (long : ¬bs.length < 32) :
    Saved S r base (Image.text bs) m
      (putAll (prepared m r base bs.length) r (keccakWords [base]) 0 (Bytes.pack bs)) := by
  have sep := input.sep
  simp only [Image.text, long, ↓reduceIte] at sep ⊢
  have keeps := putAll_keeps r (keccakWords [base]) (prepared m r base bs.length) 0 (Bytes.pack bs)
  refine ⟨Image.Writes.header sep (writes_row sep.body _), keeps.2.1.trans ?_, ?_⟩
  · cases r <;> rfl
  · rw [keeps.1]
    exact scratch (Nat.le_trans input.room S.scratch_le_floor) base

theorem store (rs : Reads g.nextVar [slot]) (rp : Reads g.nextVar [p])
    (stable : Stable g.nextVar pre)
    (input : ∀ s m, pre s m → StoreInput S r base P bs slot p s m)
    {rest : LowerM Ir.Code}
    (cont : ∀ g₁, g.Le g₁ → Sat rest g₁ fun code g₂ => ∀ g', g₂.Le g' →
      Does S.c code (fun s m => ∃ m₀, pre s m₀ ∧ Saved S r base (Image.text bs) m₀ m) (post g')) :
    Sat (storeString r slot p rest) g fun code g' => Does S.c code pre (post g') := by
  let n := Ir.Expr.var g.nextVar
  let start (s : Ir.Scope) (m : Ir.Machine) :=
    pre s m ∧ n.eval S.c s.vars = BitVec.ofNat 256 bs.length
  let out (m : Ir.Machine) (_ : List U256) (m' : Ir.Machine) :=
    Saved S r base (Image.text bs) m m'
  unfold storeString
  refine Sat.bind (Sim.Sat.freshVar_le fun g₁ le₁ fresh => ?_)
  have rn : Reads g₁.nextVar [n] := Reads.var (by rw [fresh]; exact Nat.lt_succ_self _)
  have stable₁ : Stable g₁.nextVar start := (stable.mono le₁.vars).and (Stable.eval rn _)
  refine Sat.bind ((Codec.merge_does (c := S.c) (post := post) 0 _ _ g₁ start stable₁ out
    ?_ ?_).mono fun code _ run => Sat.pure' ?_)
  rotate_left 2
  · intro s m hp
    have h := input _ _ hp
    have low := h.text.1
    have top := h.text.2.1
    have high := h.heap.high
    have clear : ∀ cl, S.c.cells = some cl → cl.hi ≤ P :=
      fun cl found => Nat.le_trans (S.cells_le_floor cl found) low
    rw [Ir.Code.run, h.ptr, Codec.toNat_lit (by omega), hit_above clear, h.text.2.2.2.1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact run _ m ⟨stable s m _ _ (Nat.le_refl _) hp, by simp [n, Ir.Expr.eval, Ir.Vars.set]⟩
  · intro ws g₂ le₂ _ _
    refine (cont g₂ (le₁.trans le₂)).mono fun _ _ run g' le => (run g' le).weaken ?_
    rintro s m ⟨m₀, ⟨hp, _⟩, saved⟩
    exact ⟨m₀, hp, saved⟩
  · intro j g₂ le₂
    refine Sat.bind (Sim.Sat.freshVar_le fun g₃ le₃ _ => ?_)
    refine Sat.bind (Sat.pure' (Sat.bind (Sat.pure' ?_)))
    refine Sat.bind (Sim.Sat.freshVar_le fun g₄ le₄ fresh₄ => ?_)
    let first := Ir.Expr.var g₃.nextVar
    let copying (end_ : Lowering) (s : Ir.Scope) (m' : Ir.Machine) :=
      ∃ m, (∃ old, start {s with joins := old} m) ∧ ¬bs.length < 32 ∧
        first.eval S.c s.vars = keccakWords [base] ∧ m' = prepared m r base bs.length ∧
        ∀ m'', Saved S r base (Image.text bs) m m'' → post end_ (s.joins j [] m'')
    have rf : Reads g₄.nextVar [first] := Reads.var (by rw [fresh₄]; exact Nat.lt_succ_self _)
    have le := le₂.trans (le₃.trans le₄)
    refine Sat.bind ((Sim.Sat.forall g fun end_ =>
      StorageCopy.copy (c := S.c) (reading := false) (pre := copying end_) (r := r) (P := P)
        (base := keccakWords [base]) (ws := Bytes.pack bs) (post := fun _ => post end_)
        rf (rp.mono (le₁.trans le).vars) ?_ ?_).mono fun code g₅ runs =>
          Sat.bind (Sat.pure' (Sat.pure' ?_)))
    · rintro s _ ⟨m, ⟨old, hp, size⟩, _, hashed, rfl, _⟩
      have h := input _ _ hp
      have low := h.text.1
      have top := h.text.2.1
      have high := h.heap.high
      refine ⟨?_, hashed, h.ptr, fun cl eq => Nat.le_trans (S.cells_le_floor cl eq) low, ?_, ?_⟩
      · rw [Bytes.length_pack]
        exact Comparison.wordsOf_eval _ _ n (by rw [size, Codec.toNat_lit (by omega)]) (by omega)
      · rw [Bytes.length_pack]
        omega
      · simp only [Bool.false_eq_true, ↓reduceIte, prepared, Bytes.length_pack]
        rw [← wordsAt_congr (scratch (Nat.le_trans h.room S.scratch_le_floor) base) (by omega)]
        exact h.text.2.2.2.2
    · intro g₅ _
      refine Sat.pure' ?_
      rintro s _ ⟨_, ⟨m, ⟨old, hp, _⟩, long, _, rfl, finish⟩, rfl⟩
      exact finish _ (save_long (input _ _ hp) long)
    · rintro s m ⟨⟨old, hp, size⟩, finish⟩
      have h := input _ _ hp
      have top := h.text.2.1
      have high := h.heap.high
      change n.eval S.c s.vars = _ at size
      rw [Ir.Code.run, eval_lt_lit _ _ (by decide : 32 < 2 ^ 256), size, Codec.toNat_lit (by omega)]
      by_cases short : bs.length < 32
      · rw [ite_eq_left (by simp [short, Ir.ofBool])]
        have h' : StoreInput S r base P bs slot p s m :=
          ⟨h.key, h.ptr, h.heap, h.text, h.room, h.sep⟩
        obtain ⟨m', saved, eq⟩ := short_store h' size short (rs.mono (le₁.trans le₂).vars)
          (rn.mono le₂.vars) j
        rw [eq]
        exact finish [] m' rfl saved
      · rw [ite_eq_right (by simp [short, Ir.ofBool])]
        have key : slot.eval S.c s.vars = base := h.key
        rw [run_sstore, key, long_write size]
        rw [run_hash (S := S) h.room (h.heap.put _ _ _) key g₃.nextVar code]
        exact runs g₅ _ _ ⟨m, ⟨old, stable₁ _ _ _ _ (le₂.trans le₃).vars ⟨hp, size⟩⟩, short,
          by simp [first, Ir.Expr.eval, Ir.Vars.set], by cases r <;> rfl,
          fun _ saved => finish [] _ rfl saved⟩

end Omegyu.Compile.Sim.StorageHeader
