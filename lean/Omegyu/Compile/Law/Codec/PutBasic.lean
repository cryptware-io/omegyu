import Omegyu.Compile.Law.Codec.Lay
import Omegyu.Compile.Law.Codec.Grow
import Omegyu.Compile.Law.Codec.Read
import Omegyu.Compile.Law.Codec.Load

/-!
# What writing a component of an encoding must do

`PutLaw τ`: the code `put τ` makes for a value `x` whose leaves `ls` are in
memory from `lo` up to the heap (`Leaves`), for a component of a tuple at
`B` whose head is at `B + h` and whose tail starts at `B + T`, writes the
component's head (`headOf`: the offset `T` of a dynamic one, the encoding
of a static one) and a dynamic one's encoding there (`tailOf`), changes
nothing else (`Wrote`), and goes on with where the tails then end.  It
writes from `B` on, at or above the heap, so the values it reads stay as
they are; it reads them from `lo` on, above the cells a guard protects.

`does_mstore`, `does_mload`, `does_mcopy`: what each access does.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- The addresses from `a` below `a + n`. -/
def Within (a n i : Nat) : Prop := a ≤ i ∧ i < a + n

/-- `m` is `m₀` with memory changed only where `R` holds. -/
structure Wrote (m₀ m : Ir.Machine) (R : Nat → Prop) : Prop where
  rest : m = { m₀ with memory := m.memory }
  keep : ∀ i, ¬ R i → m.memory i = m₀.memory i

theorem Wrote.refl (m : Ir.Machine) (R : Nat → Prop) : Wrote m m R := ⟨rfl, fun _ _ => rfl⟩

theorem Wrote.trans {m₀ m₁ m₂ : Ir.Machine} {R₁ R₂ R : Nat → Prop} (a : Wrote m₀ m₁ R₁)
    (b : Wrote m₁ m₂ R₂) (h₁ : ∀ i, R₁ i → R i) (h₂ : ∀ i, R₂ i → R i) : Wrote m₀ m₂ R := by
  refine ⟨?_, fun i out => (b.keep i fun r => out (h₂ i r)).trans
    (a.keep i fun r => out (h₁ i r))⟩
  exact b.rest.trans (congrArg (fun m : Ir.Machine => { m with memory := m₂.memory }) a.rest)

theorem Wrote.mono {m₀ m : Ir.Machine} {R R' : Nat → Prop} (w : Wrote m₀ m R)
    (le : ∀ i, R i → R' i) : Wrote m₀ m R' :=
  ⟨w.rest, fun i out => w.keep i fun r => out (le i r)⟩

/-- A write of bytes changes memory where they go only. -/
theorem Wrote.write (m : Ir.Machine) (t : Nat) (data : ByteArray) :
    Wrote m { m with memory := m.memory.write t data } (Within t data.size) :=
  ⟨rfl, fun i out => Ir.Memory.write_apart _ (by unfold Within at out; omega)⟩

/-- A word stored changes its bytes only. -/
theorem Wrote.storeWord (m : Ir.Machine) (t : Nat) (w : U256) :
    Wrote m { m with memory := m.memory.storeWord t w } (Within t 32) := by
  have := Wrote.write m t w.toBytes
  rw [U256.size_toBytes] at this
  exact this

theorem storedAt_apart : (M : Ir.Memory) → (base : Nat) → (ws : List U256) → (i : Nat) →
    ¬ Within base (32 * ws.length) i → storedAt M base ws i = M i
  | _, _, [], _, _ => rfl
  | M, base, w :: ws, i, out => by
    simp only [storedAt]
    unfold Within at out
    simp only [List.length_cons] at out
    rw [storedAt_apart _ (base + 32) ws i (by unfold Within; omega)]
    show M.write base w.toBytes i = M i
    exact Ir.Memory.write_apart _ (by rw [U256.size_toBytes]; omega)

/-- Words stored a word apart change their bytes only. -/
theorem Wrote.storedAt (m : Ir.Machine) (base : Nat) (ws : List U256) :
    Wrote m { m with memory := storedAt m.memory base ws } (Within base (32 * ws.length)) :=
  ⟨rfl, fun _ out => storedAt_apart _ _ _ _ out⟩

/-- Words where nothing was written are as they were. -/
theorem wordsAt_wrote {m₀ m : Ir.Machine} {R : Nat → Prop} (w : Wrote m₀ m R) {a n : Nat}
    (apart : ∀ i, a ≤ i → i < a + 32 * n → ¬ R i) :
    wordsAt m.memory a n = wordsAt m₀.memory a n :=
  wordsAt_agree fun i lo hi => w.keep i (apart i lo hi)

/-- The first words of a copy are the first words of the source. -/
theorem wordsAt_copy (M : Ir.Memory) (t P n k : Nat) (le : 32 * k ≤ n) :
    wordsAt (M.write t (M.read P n)) t k = wordsAt M P k :=
  wordsAt_copy_slice M t P n 0 k (by omega)

/-- A word stored is read back. -/
theorem wordsAt_storeWord (M : Ir.Memory) (t : Nat) (w : U256) :
    wordsAt (M.storeWord t w) t 1 = [w] := by
  simp only [wordsAt, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Nat.add_zero,
    loadWord_storeWord_self]

/-- Values in memory below the heap keep their leaves across writes from
the heap on. -/
theorem Leaves.wrote {m₀ m : Ir.Machine} {R : Nat → Prop} {lo : Nat} {τ : Ty} {x : τ.denote}
    {ls : List U256} (w : Wrote m₀ m R) (above : ∀ i, R i → m₀.heap ≤ i)
    (high : m₀.heap < 2 ^ 64) (leaves : Leaves m₀.memory lo m₀.heap τ x ls) :
    Leaves m.memory lo m.heap τ x ls := by
  have heap : m.heap = m₀.heap := by rw [w.rest]
  rw [heap]
  exact Leaves.grow (fun i _ lt => (w.keep i fun r => absurd (above i r) (by omega)).symm)
    (Nat.le_refl _) high τ x ls leaves

/-! ### Accesses -/

/-- A word stored. -/
theorem does_mstore {c : Ir.Context} {a v : Ir.Expr} {rest : Ir.Code}
    {pre : Ir.Scope → Ir.Machine → Prop} {post : Ir.Outcome → Prop} (A : Nat) (V : U256)
    (eval : ∀ s m, pre s m → (a.eval c s.vars).toNat = A ∧ v.eval c s.vars = V ∧
      ∀ g, c.cells = some g → g.hi ≤ A)
    (k : Does c rest (fun s m => ∃ m₀, pre s m₀ ∧
      m = { m₀ with memory := m₀.memory.storeWord A V }) post) :
    Does c (.mstore a v rest) pre post := by
  intro s m h
  obtain ⟨at_, val, clear⟩ := eval s m h
  simp only [Ir.Code.run, at_, val, hit_above clear, Bool.false_eq_true, ↓reduceIte]
  exact k s _ ⟨m, h, rfl⟩

/-- A word read into a fresh variable. -/
theorem does_mload {c : Ir.Context} {v : Ir.Var} {a : Ir.Expr} {rest : Ir.Code}
    {pre : Ir.Scope → Ir.Machine → Prop} {post : Ir.Outcome → Prop} (n A : Nat) (fresh : n ≤ v)
    (stable : Stable n pre) (eval : ∀ s m, pre s m → (a.eval c s.vars).toNat = A ∧
      ∀ g, c.cells = some g → g.hi ≤ A)
    (k : Does c rest (fun s m => pre s m ∧
      (Ir.Expr.var v).eval c s.vars = m.memory.loadWord A) post) :
    Does c (.mload v a rest) pre post := by
  intro s m h
  obtain ⟨at_, clear⟩ := eval s m h
  simp only [Ir.Code.run, at_, hit_above clear, Bool.false_eq_true, ↓reduceIte]
  refine k _ m ⟨stable s m v _ fresh h, ?_⟩
  simp [Ir.Expr.eval, Ir.Vars.set]

/-- Bytes copied within memory. -/
theorem does_mcopy {c : Ir.Context} {t src size : Ir.Expr} {rest : Ir.Code}
    {pre : Ir.Scope → Ir.Machine → Prop} {post : Ir.Outcome → Prop} (T P N : Nat)
    (eval : ∀ s m, pre s m → (t.eval c s.vars).toNat = T ∧ (src.eval c s.vars).toNat = P ∧
      (size.eval c s.vars).toNat = N ∧ (∀ g, c.cells = some g → g.hi ≤ T) ∧
      ∀ g, c.cells = some g → g.hi ≤ P)
    (k : Does c rest (fun s m => ∃ m₀, pre s m₀ ∧
      m = { m₀ with memory := m₀.memory.write T (m₀.memory.read P N) }) post) :
    Does c (.mcopy t src size rest) pre post := by
  intro s m h
  obtain ⟨at_, from_, n, clearT, clearP⟩ := eval s m h
  simp only [Ir.Code.run, at_, from_, n, hit_above clearT, hit_above clearP, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  exact k s _ ⟨m, h, rfl⟩

/-! ### The law -/

/-- A component's words in the head of its tuple: a dynamic one's offset
`T` to its encoding, a static one's encoding. -/
def headOf (τ : Ty) (x : τ.denote) (T : Nat) : List U256 :=
  if τ.dynamic then [BitVec.ofNat 256 T] else τ.encode x

/-- A component's words in the tail of its tuple: a dynamic one's
encoding, none of a static one. -/
def tailOf (τ : Ty) (x : τ.denote) : List U256 := if τ.dynamic then τ.abi x else []

theorem length_tailOf (τ : Ty) (x : τ.denote) : (tailOf τ x).length = tailWords τ x := by
  unfold tailOf tailWords
  split <;> rfl

/-- Where a component's head and tail are written. -/
def Spans (B h T hs tw : Nat) (i : Nat) : Prop :=
  Within (B + h) (32 * hs) i ∨ Within (B + T) (32 * tw) i

/-- What the code a component's writer continues with may know: the
machine is one where `pre` held with the component's head and tail
written, and `t'` is where the tails then end. -/
def Put (c : Ir.Context) (pre : Ir.Scope → Ir.Machine → Prop) (τ : Ty) (x : τ.denote)
    (B h T : Nat) (t' : Ir.Expr) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  ∃ m₀, pre s m₀ ∧ Wrote m₀ m (Spans B h T τ.headSize (tailWords τ x)) ∧
    wordsAt m.memory (B + h) τ.headSize = headOf τ x T ∧
    wordsAt m.memory (B + T) (tailWords τ x) = tailOf τ x ∧
    t'.eval c s.vars = BitVec.ofNat 256 (T + 32 * tailWords τ x)

/-- What the writer of a component needs where it starts: the addresses,
the value's leaves `ls` in memory from `lo` on, above the guarded cells,
up to the heap, and the encoding from `B` on, at or above the heap, the
head before the tail, all below `2 ^ 256`. -/
def PutPre (c : Ir.Context) (ws : List Ir.Expr) (base head tail : Ir.Expr) (τ : Ty)
    (x : τ.denote) (ls : List U256) (B h T lo : Nat) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  base.eval c s.vars = BitVec.ofNat 256 B ∧ head.eval c s.vars = BitVec.ofNat 256 (B + h) ∧
    tail.eval c s.vars = BitVec.ofNat 256 T ∧ ws.map (·.eval c s.vars) = ls ∧
    Leaves m.memory lo m.heap τ x ls ∧ (∀ g, c.cells = some g → g.hi ≤ lo) ∧ lo ≤ m.heap ∧
    m.heap < 2 ^ 64 ∧ m.heap ≤ B ∧ h + 32 * τ.headSize ≤ T ∧
    B + T + 32 * tailWords τ x < 2 ^ 256

/-- The law of the code writing a component of type `τ`. -/
def PutLaw (τ : Ty) : Prop :=
  ∀ {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} (ws : List Ir.Expr)
    (base head tail : Ir.Expr) (x : τ.denote) (ls : List U256) (B h T lo : Nat)
    (use : Ir.Expr → LowerM Ir.Code) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop),
    τ.small = true → Stable g.nextVar pre → Sim.Reads g.nextVar ws →
    Sim.Reads g.nextVar [base] → Sim.Reads g.nextVar [head] → Sim.Reads g.nextVar [tail] →
    (∀ s m, pre s m → PutPre c ws base head tail τ x ls B h T lo s m) →
    (∀ t' g₁, g.Le g₁ → Sim.Reads g₁.nextVar [t'] →
      Sat (use t') g₁ fun k g₂ => Does c k (Put c pre τ x B h T t') (post g₂)) →
    Sat (put τ ws base head tail use) g fun code g' => Does c code pre (post g')

end Omegyu.Compile.Codec
