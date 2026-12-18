import Omegyu.Compile.Law.Lower.StoragePayload
import Omegyu.Compile.Law.Codec.Allocate

/-!
# Reading a byte string from persistent or transient storage

Short and long values join with a pointer to the reconstructed buffer.
Both paths can fail the ordinary heap limit check.
-/

namespace Omegyu.Compile.Sim.StorageHeader

open LowerM
open Codec (Does Stable Grown)

structure Loaded (S : Setting) (bs : List UInt8) (m : Ir.Machine) (ws : List U256)
    (m' : Ir.Machine) : Prop where
  ptr : ws = [BitVec.ofNat 256 m.heap]
  text : Text m'.memory m.heap m'.heap m.heap bs
  le : m.heap ≤ m'.heap
  agree : ∀ i, S.floor ≤ i → i < m.heap → m.memory i = m'.memory i
  heap : Heap S.c S.lo m'
  rest : m' = {m with memory := m'.memory, heap := m'.heap}

variable {S : Setting} {r : Region} {base : U256} {bs : List UInt8}
  {slot h n : Ir.Expr} {g : Lowering} {pre : Ir.Scope → Ir.Machine → Prop}
  {post : Lowering → Ir.Outcome → Prop} {j : Ir.Join} {Q : Ir.Outcome → Prop}

theorem filled {m m' : Ir.Machine} (heap : Heap S.c S.lo m) (grow : Grown m m')
    (ws : List U256) (M : Ir.Memory)
    (init : ∀ i, S.floor ≤ i →
      m'.memory.storeWord m.heap (BitVec.ofNat 256 bs.length) i = M i)
    (size : m.heap + 32 + 32 * ws.length ≤ m'.heap)
    (room : (bs.length + 31) / 32 ≤ ws.length)
    (vals : ws.take ((bs.length + 31) / 32) = Bytes.pack bs) :
    Loaded S bs m [BitVec.ofNat 256 m.heap]
      {m' with memory := storedAt M (m.heap + 32) ws} := by
  have low : S.floor ≤ m.heap := heap.top.low
  refine ⟨rfl, ⟨Nat.le_refl _, ?_, grow.high, ?_, ?_⟩, grow.le, ?_, (Codec.Heap.grow heap grow).machine rfl, ?_⟩
  · change _ ≤ m'.heap
    omega
  · change (storedAt M (m.heap + 32) ws).loadWord m.heap = _
    rw [loadWord_storedAt_outside _ _ _ _ (.inl (Nat.le_refl _)),
      ← Ir.Memory.loadWord_congr init low, loadWord_storeWord_self]
  · have eq := wordsAt_storedAt M (m.heap + 32) ws 0 ((bs.length + 31) / 32) (by omega)
    simpa only [Nat.mul_zero, Nat.add_zero, List.drop_zero, vals] using eq
  · intro i above before
    change m.memory i = storedAt M (m.heap + 32) ws i
    rw [storedAt_outside _ _ _ _ (.inl (by omega)), ← init i above, grow.agree i before]
    exact (Ir.Memory.write_apart _ (.inl before)).symm
  · rw [grow.rest]

def Returns (S : Setting) (bs : List UInt8) (j : Ir.Join) (Q : Ir.Outcome → Prop)
    (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  ∀ m', Loaded S bs m [BitVec.ofNat 256 m.heap] m' →
    Q (s.joins j [BitVec.ofNat 256 m.heap] m')

def Short (S : Setting) (bs : List UInt8) (h : Ir.Expr) (j : Ir.Join) (Q : Ir.Outcome → Prop)
    (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  Heap S.c S.lo m ∧ bs.length < 32 ∧
    h.eval S.c s.vars = Bytes.toWord bs ||| BitVec.ofNat 256 (2 * bs.length) ∧
    Returns S bs j Q s m ∧ Sim.AllowsLimit Q

theorem short_load (rh : Reads g.nextVar [h]) :
    Sat (allocate (lit 64) fun p => do
      return .mstore p (.bin .shr (lit 1) (.bin .and h (lit 0xff)))
        (.mstore (plus p 32) (.bin .shl (lit 8) (.bin .shr (lit 8) h))
          (← pure (.jump j [p])))) g fun code _ => Does S.c code (Short S bs h j Q) Q := by
  refine Codec.allocate_does (post := fun _ => Q) _ 64 S.lo _ g _ ?_
    (Codec.Reads.lit _) (fun _ _ h => ⟨rfl, rfl, by decide, h.1⟩)
    (fun _ _ h over _ => h.2.2.2.2 _ over) ?_
  · rintro s m v w le ⟨heap, short, eq, rest⟩
    exact ⟨heap, short, Stable.eval rh _ s m v w le eq, rest⟩
  · intro p g₁ _ _
    refine Sat.bind (Sat.pure' (Sat.pure' ?_))
    rintro s m' ⟨m, ⟨heap, short, eq, done, _⟩, _, grow, _, ptr, end_⟩
    obtain ⟨_, len, data⟩ := short_read short eq
    have high := grow.high
    have after : ((plus p 32).eval S.c s.vars).toNat = m.heap + 32 := by
      rw [Codec.eval_plus, ptr, ← BitVec.ofNat_add, Codec.toNat_lit (by omega)]
    have clear : ∀ cl, S.c.cells = some cl → cl.hi ≤ m.heap + 32 :=
      fun cl e => Nat.le_trans (heap.guarded cl e) (Nat.le_add_right _ _)
    simp only [Ir.Code.run, ptr, Codec.toNat_lit (show m.heap < 2 ^ 256 by omega), len, data, after,
      hit_above heap.guarded, hit_above clear, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil]
    refine done _ (filled heap grow [Bytes.toWord bs] _ (fun _ _ => rfl)
      (by simp; omega) (by simp; omega) ?_)
    by_cases zero : bs.length = 0
    · simp [Bytes.pack, zero]
    · have one : (bs.length + 31) / 32 = 1 := by omega
      simp [Bytes.pack, one]

structure Long (S : Setting) (r : Region) (base : U256) (bs : List UInt8)
    (slot n : Ir.Expr) (j : Ir.Join) (Q : Ir.Outcome → Prop)
    (s : Ir.Scope) (m : Ir.Machine) : Prop where
  heap : Heap S.c S.lo m
  small : bs.length < 2 ^ 64
  key : slot.eval S.c s.vars = base
  len : n.eval S.c s.vars = BitVec.ofNat 256 bs.length
  installed : (Image.row (Bytes.pack bs)).Installed r (keccakWords [base]) m
  room : 32 ≤ S.lo
  done : Returns S bs j Q s m
  oom : Sim.AllowsLimit Q

theorem Long.stable (rs : Reads g.nextVar [slot]) (rn : Reads g.nextVar [n]) :
    Stable g.nextVar (Long S r base bs slot n j Q) := by
  intro s m v w le hp
  exact ⟨hp.heap, hp.small, Stable.eval rs _ s m v w le hp.key, Stable.eval rn _ s m v w le hp.len,
    hp.installed, hp.room, hp.done, hp.oom⟩

def withLength (m : Ir.Machine) (P len : Nat) : Ir.Machine :=
  {m with memory := m.memory.storeWord P (BitVec.ofNat 256 len)}

def receiving (m : Ir.Machine) (P len : Nat) (base : U256) : Ir.Machine :=
  let a := withLength m P len
  {a with memory := a.memory.write 0 (wordBytes [base])}

theorem long_load (rs : Reads g.nextVar [slot]) (rn : Reads g.nextVar [n]) :
    Sat (allocate (Codec.span n) fun p => do
      let first ← freshVar
      let copied ← repeated (wordsOf n) [] (StorageCopy.turn true r (.var first) p)
        fun _ => pure (.jump j [p])
      return .mstore p n (.mstore (lit 0) slot (.keccak first (lit 0) (lit 32) copied))) g
      fun code _ => Does S.c code (Long S r base bs slot n j Q) Q := by
  let len := 32 * Codec.chunks bs.length + 32
  refine Codec.allocate_does (post := fun _ => Q) _ len S.lo _ g _ (Long.stable rs rn)
    (Codec.Reads.span rn) ?_ (fun _ _ hp over _ => hp.oom _ over) ?_
  · intro s m hp
    have small := hp.small
    refine ⟨Codec.span_eval _ _ _ _ hp.len (by omega), ?_, ?_, hp.heap⟩ <;>
      unfold len Codec.chunks <;> omega
  · intro p g₁ le₁ rp
    refine Sat.bind (Sim.Sat.freshVar_le fun g₂ le₂ fresh => ?_)
    let first := Ir.Expr.var g₁.nextVar
    have rf : Reads g₂.nextVar [first] := Reads.var (by rw [fresh]; exact Nat.lt_succ_self _)
    let copying (P : Nat) (s : Ir.Scope) (m₂ : Ir.Machine) :=
      ∃ m m₁, Long S r base bs slot n j Q s m ∧ Grown m m₁ ∧ P = m.heap ∧
        m₁.heap = P + len ∧ p.eval S.c s.vars = BitVec.ofNat 256 P ∧
        first.eval S.c s.vars = keccakWords [base] ∧ m₂ = receiving m₁ P bs.length base
    refine Sat.bind ((Sim.Sat.forall 0 fun P =>
      StorageCopy.copy (reading := true) (c := S.c) (pre := copying P) (r := r) (P := P)
        (base := keccakWords [base]) (ws := Bytes.pack bs) (post := fun _ => Q)
        rf (rp.mono le₂.vars) ?_ ?_).mono fun code _ runs => Sat.pure' ?_)
    · rintro s _ ⟨m, m₁, hp, grow, rfl, _, ptr, hashed, rfl⟩
      have high := hp.heap.high
      have small := hp.small
      refine ⟨?_, hashed, ptr, hp.heap.guarded, ?_, ?_⟩
      · rw [Bytes.length_pack]
        exact Comparison.wordsOf_eval _ _ n (by rw [hp.len, Codec.toNat_lit (by omega)]) small
      · rw [Bytes.length_pack]
        omega
      · simp only [↓reduceIte]
        rw [grow.rest]
        cases r <;> exact hp.installed
    · intro g₃ _
      refine Sat.pure' ?_
      rintro s _ ⟨_, ⟨m, m₁, hp, grow, rfl, top, ptr, _, rfl⟩, rfl⟩
      simp only [Ir.Code.run, List.map_cons, List.map_nil, ptr]
      refine hp.done _ (filled hp.heap grow (Bytes.pack bs) _
        (scratch (Nat.le_trans hp.room S.scratch_le_floor) base) ?_ ?_ ?_)
      · rw [Bytes.length_pack, top]
        unfold len Codec.chunks
        omega
      · simp
      · rw [← Bytes.length_pack, List.take_length]
    · rintro s m₁ ⟨m, hp, heap, grow, _, ptr, top⟩
      have high := heap.high
      rw [Ir.Code.run, ptr, Codec.toNat_lit (by omega), hit_above heap.guarded]
      simp only [Bool.false_eq_true, ↓reduceIte, hp.len]
      have heap₁ : Heap S.c S.lo (withLength m₁ m.heap bs.length) :=
        (Codec.Heap.grow heap grow).machine rfl
      erw [run_hash (S := S) hp.room heap₁ hp.key g₁.nextVar code]
      exact runs m.heap _ _ ⟨m, m₁, Long.stable rs rn s m _ _ le₁.vars hp, grow, rfl, top,
        Stable.eval rp _ s m₁ _ _ (Nat.le_refl _) ptr, by simp [first, Ir.Expr.eval, Ir.Vars.set],
        rfl⟩

structure LoadInput (S : Setting) (r : Region) (base : U256) (bs : List UInt8) (slot : Ir.Expr)
    (s : Ir.Scope) (m : Ir.Machine) : Prop where
  heap : Heap S.c S.lo m
  key : slot.eval S.c s.vars = base
  small : bs.length < 2 ^ 64
  installed : (Image.text bs).Installed r base m
  room : 32 ≤ S.lo

-- Report a changed loop at the application of its law, without unfolding the whole emitter.
attribute [local irreducible] LowerM.Sat repeated allocate

theorem load (rs : Reads g.nextVar [slot]) (stable : Stable g.nextVar pre)
    (input : ∀ s m, pre s m → LoadInput S r base bs slot s m)
    (oom : ∀ s m, pre s m → ∀ g', Sim.AllowsLimit (post g'))
    {use : Ir.Expr → LowerM Ir.Code}
    (cont : ∀ p g₁, g.Le g₁ → Reads g₁.nextVar [p] → Sat (use p) g₁ fun code g₂ =>
      ∀ g', g₂.Le g' → Does S.c code
        (fun s m => ∃ m₀, pre s m₀ ∧ Loaded S bs m₀ [p.eval S.c s.vars] m) (post g')) :
    Sat (loadString r slot use) g fun code g' => Does S.c code pre (post g') := by
  let h := Ir.Expr.var g.nextVar
  let start (s : Ir.Scope) (m : Ir.Machine) :=
    pre s m ∧ h.eval S.c s.vars = region m r base
  unfold loadString
  refine Sat.bind (Sim.Sat.freshVar_le fun g₁ le₁ fresh => ?_)
  have rh : Reads g₁.nextVar [h] := Reads.var (by rw [fresh]; exact Nat.lt_succ_self _)
  have stable₁ : Stable g₁.nextVar start :=
    fun s m v w le hp => ⟨stable.mono le₁.vars _ _ _ _ le hp.1, Stable.eval rh _ s m v w le hp.2⟩
  refine Sat.bind ((Codec.merge_does (c := S.c) (post := post) 1 _ _ g₁ start stable₁
    (Loaded S bs) ?_ ?_).mono fun code _ run => Sat.pure' ?_)
  · intro ws g₂ le₂ reads _
    refine Sat.bind (oneWord_sat fun p eq => ?_)
    subst ws
    refine (cont _ _ (le₁.trans le₂) reads).mono fun _ _ run g' le => (run g' le).weaken ?_
    rintro s m ⟨m₀, ⟨hp, _⟩, loaded⟩
    exact ⟨m₀, hp, loaded⟩
  · intro j g₂ le₂
    refine Sat.bind ((sat_withLe (Sim.Sat.forall g fun end_ =>
      short_load (S := S) (bs := bs) (Q := post end_) (rh.mono le₂.vars))).mono
        fun short g₃ ⟨le₃, shortOk⟩ => ?_)
    let e := Ir.Expr.bin .shr (lit 1) h
    have re : Reads g₃.nextVar [e] :=
      Codec.Reads.bin.mpr ⟨Codec.Reads.lit _, rh.mono (le₂.trans le₃).vars⟩
    have rs₃ := rs.mono (le₁.trans (le₂.trans le₃)).vars
    refine Sat.bind ((Sim.Sat.forall g fun end_ =>
      Codec.named_does (c := S.c) (pre := Long S r base bs slot e j (post end_))
        (post := fun _ => post end_) (Long.stable rs₃ re) re ?_).mono
      fun long g₄ longOk => Sat.pure' ?_)
    · intro n g₄ le₄ rn
      refine (long_load (S := S) (r := r) (base := base) (bs := bs)
        (Q := post end_) (rs₃.mono le₄.vars) rn).mono fun _ _ run => run.weaken ?_
      rintro s m ⟨hp, eq⟩
      exact ⟨hp.heap, hp.small, hp.key, eq.trans hp.len, hp.installed, hp.room, hp.done, hp.oom⟩
    · rintro s m ⟨⟨old, hp, header⟩, finish⟩
      have facts := input _ _ hp
      have installed := facts.installed
      have done : Returns S bs j (post g₄) s m := fun _ ok => finish _ _ rfl ok
      change h.eval S.c s.vars = region m r base at header
      rw [Ir.Code.run]
      unfold Image.text at installed
      split at installed
      · next small =>
        have eq := header.trans installed.one
        rw [ite_eq_right (fun ne => ne (short_read small eq).1)]
        exact shortOk g₄ s m ⟨facts.heap, small, eq, done, oom _ _ hp _⟩
      · obtain ⟨len, payload⟩ := installed.header
        obtain ⟨flag, size⟩ := long_read bs.length facts.small (header.trans len)
        rw [ite_eq_left flag]
        exact longOk g₄ s m ⟨facts.heap, facts.small, facts.key, size, payload, facts.room,
          done, oom _ _ hp _⟩
  · intro s m hp
    rw [run_sload, (input _ _ hp).key]
    exact run _ m ⟨stable s m _ _ (Nat.le_refl _) hp, by simp [h, Ir.Expr.eval, Ir.Vars.set]⟩

end Omegyu.Compile.Sim.StorageHeader
