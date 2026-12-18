import Omegyu.Compile.Law.Codec.Memory
import Omegyu.Compile.Law.Codec.Resident
import Omegyu.Compile.Law.Codec.Copy

/-!
# Dynamic ABI input

The source of a payload determines how the code reads words and obtains a
pointer to a validated byte range. A memory payload borrows those bytes
from the input. Calldata is copied on demand.

Mutation checks on the isolated memory operations. Loading one byte later
breaks `padding_does`. Advancing the borrowed pointer by one word breaks
`span_does`. Counting from memory zero breaks `Ready.wordsEval`.

Adding one to a named word breaks `namedWord_does`. Comparing an offset
to its head address breaks `offset_does`.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- A source together with the bytes and bounds used to interpret it.
For memory, only bytes in the specified interval are significant. -/
inductive Payload (c : Ir.Context) where
  | call
  | mem (start stop : Ir.Expr) (lo hi : Nat) (bytes : Nat → UInt8) (n : Nat)
      (rs : Sim.Reads n [start]) (rz : Sim.Reads n [stop])

namespace Payload

variable {c : Ir.Context}

def source : Payload c → Source
  | .call => calldata
  | .mem start stop .. => memory start stop

def first : Payload c → Nat
  | .call => 4
  | .mem _ _ lo .. => lo

def bytes : Payload c → Nat → UInt8
  | .call => dataByte c.calldata
  | .mem _ _ _ _ D .. => D

def model : (d : Payload c) → Model c d.source
  | .call => calldataModel c
  | .mem start stop lo hi D n _ rz => memoryModel c start stop (wordOf D) lo hi n rz

abbrev stop (d : Payload c) := d.model.stop
abbrev word (d : Payload c) := d.model.W
abbrev vars (d : Payload c) := d.model.vars
def limit (d : Payload c) := (d.stop - d.first) / 32

theorem word_eq (d : Payload c) (a : Nat) : d.word a = wordOf d.bytes a := by
  cases d
  · exact dataWord_wordOf c.calldata a
  · rfl

theorem limit_lt {d : Payload c} (fits : d.stop < 2 ^ 64) : d.limit < 2 ^ 256 := by
  unfold limit
  omega

/-- Memory payloads are held in the borrowed range. No condition on bytes
after `hi` is needed, even for a final padding check. -/
def Held (buf : Buffer) (s : Ir.Scope) (m : Ir.Machine) : Payload c → Prop
  | .call => True
  | .mem start end_ lo hi D .. =>
    start.eval c s.vars = BitVec.ofNat 256 lo ∧ end_.eval c s.vars = BitVec.ofNat 256 hi ∧
    buf.lo ≤ lo ∧ hi ≤ buf.stop ∧ ∀ i, lo ≤ i → i < hi → m.memory i = D i

/-- All addresses are relative to a tuple within the payload. -/
structure Ready (d : Payload c) (buf : Buffer) (b : Nat) (s : Ir.Scope) (m : Ir.Machine) : Prop where
  low : d.first ≤ b
  within : d.first ≤ d.stop
  held : Held buf s m d

variable {d : Payload c} {buf : Buffer} {b : Nat} {s : Ir.Scope} {m : Ir.Machine}

theorem Ready.later {b' : Nat} (r : d.Ready buf b s m) (le : b ≤ b') :
    d.Ready buf b' s m := ⟨Nat.le_trans r.low le, r.within, r.held⟩

theorem Ready.stopEval (r : d.Ready buf b s m) :
    d.source.stop.eval c s.vars = BitVec.ofNat 256 d.stop := by
  cases d with
  | call => rfl
  | mem => exact r.held.2.1

theorem Ready.inv {f : Nat} (r : d.Ready buf b s m) (safe : buf.Safe c f)
    (fits : d.stop < 2 ^ 64) : d.model.inv s m := by
  cases d with
  | call => exact fits
  | mem start end_ lo hi D n rs rz =>
    obtain ⟨_, stop, low, _, held⟩ := r.held
    refine ⟨stop, fits, fun a ha h => ⟨hit_above fun cl found =>
      Nat.le_trans (safe.clear cl found) (Nat.le_trans low ha), ?_⟩⟩
    rw [loadWord_wordOf]
    exact (wordOf_eq_iff _ _ _ _).mpr fun i lt => held _ (by omega) (by omega)

theorem start_le (d : Payload c) : d.model.start ≤ d.first := by
  cases d
  · exact Nat.zero_le _
  · exact Nat.le_refl _

/-- The count bound for zero-word elements counts complete words in
the payload, excluding the selector or preceding memory. -/
theorem Ready.wordsEval (r : d.Ready buf b s m) (fits : d.stop < 2 ^ 64) :
    d.source.words.eval c s.vars = BitVec.ofNat 256 d.limit := by
  have eq : d.source.words.eval c s.vars =
      Ir.Op2.eval .shr (BitVec.ofNat 256 5)
        (BitVec.ofNat 256 d.stop - BitVec.ofNat 256 d.first) := by
    cases d with
    | call => rfl
    | mem start end_ lo hi D n rs rz =>
      change Ir.Op2.eval .shr _ (end_.eval c s.vars - start.eval c s.vars) = _
      rw [r.held.1, r.held.2.1]
      rfl
  have le := r.within
  rw [eq, shr_lit _ 5 (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, toNat_lit (by omega), toNat_lit (by omega)]; exact le),
    toNat_lit (by omega), toNat_lit (by omega), toNat_lit (limit_lt fits),
    Nat.shiftRight_eq_div_pow, limit]

/-- Changing the loop variables leaves all source addresses unchanged,
and a grown heap preserves the borrowed bytes. -/
theorem Ready.move {s' : Ir.Scope} {m' : Ir.Machine} {f : Nat} (r : d.Ready buf b s m)
    (safe : buf.Safe c f) (below : f ≤ m.heap) (grown : Grown m m')
    (same : ∀ i < d.vars, s'.vars i = s.vars i) : d.Ready buf b s' m' := by
  refine ⟨r.low, r.within, ?_⟩
  cases d with
  | call => trivial
  | mem start end_ lo hi D n rs rz =>
    obtain ⟨a, z, low, top, held⟩ := r.held
    have bound := safe.end_
    exact ⟨(Ir.Expr.eval_congr c start fun i h => same i (Reads.one.mp rs i h)).trans a,
      (Ir.Expr.eval_congr c end_ fun i h => same i (Reads.one.mp rz i h)).trans z, low, top,
      fun i l h => (grown.agree i (by omega)).symm.trans (held i l h)⟩

/-- `source.string` provides a pointer to the specified bytes, either in
the input buffer or above the allocation fence. -/
theorem span_does (d : Payload c) {post : Lowering → Ir.Outcome → Prop}
    (start size : Ir.Expr) (a n fresh : Nat) (buf : Buffer)
    (k : Ir.Expr → LowerM Ir.Code) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (stable : Stable g.nextVar pre) (grows : GrowStable pre)
    (rs : Sim.Reads g.nextVar [start]) (rn : Sim.Reads g.nextVar [size])
    (eval : ∀ s m, pre s m → d.Ready buf a s m ∧ d.stop < 2 ^ 64 ∧
      start.eval c s.vars = BitVec.ofNat 256 a ∧ size.eval c s.vars = BitVec.ofNat 256 n ∧
      n % 32 = 0 ∧ a + n ≤ d.stop ∧ Heap c fresh m ∧ buf.Safe c fresh)
    (oom : ∀ g', Sim.AllowsLimit (post g'))
    (cont : ∀ p g₁, g.Le g₁ → Sim.Reads g₁.nextVar [p] → Sat (k p) g₁ fun code g₂ =>
      Does c code (fun s m => pre s m ∧ ∃ P, buf.lo ≤ P ∧
        p.eval c s.vars = BitVec.ofNat 256 P ∧ P + n ≤ m.heap ∧
        (P + n ≤ buf.stop ∨ fresh ≤ P) ∧
        ∀ j < n, m.memory (P + j) = d.bytes (a + j)) (post g₂)) :
    Sat (d.source.string start size k) g fun code g' => Does c code pre (post g') := by
  cases d with
  | call =>
    refine copy_does start size a n fresh k g pre stable grows rs rn (fun s m hp => ?_) oom
      fun p g₁ le rp => (cont p g₁ le rp).mono fun _ _ does => does.weaken ?_
    · obtain ⟨_, fits, atA, atN, whole, ends, heap, _⟩ := eval s m hp
      exact ⟨atA, by omega, atN, whole, by omega, heap⟩
    · rintro s m ⟨hp, P, low, atP, top, hold⟩
      obtain ⟨_, _, _, _, _, _, _, safe⟩ := eval s m hp
      exact ⟨hp, P, Nat.le_trans safe.low low, atP, Nat.le_of_eq top.symm, .inr low, hold⟩
  | mem first last lo hi D n' r₁ r₂ =>
    refine (cont start g (.refl _) rs).mono fun _ _ does => does.weaken ?_
    intro s m hp
    obtain ⟨ready, _, atA, _, _, ends, heap, safe⟩ := eval s m hp
    obtain ⟨_, _, low, top, held⟩ := ready.held
    have startLe : lo ≤ a := ready.low
    change a + n ≤ hi at ends
    have high := safe.end_
    have room := heap.low
    exact ⟨hp, a, by omega, atA, by omega, .inl (by omega),
      fun j lt => held _ (by omega) (by omega)⟩

/-- Only the high `n` bytes of the load must lie in the payload. The rest
may include bytes written after the input was copied, including when the
address is exactly the end and no padding is required. -/
theorem padding_does (d : Payload c) {post : Lowering → Ir.Outcome → Prop}
    (offset : Ir.Expr) (a n fresh : Nat) (buf : Buffer)
    (k : Ir.Expr → LowerM Ir.Code) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (stable : Stable g.nextVar pre) (le : n ≤ 32)
    (eval : ∀ s m, pre s m → d.Ready buf a s m ∧ d.stop < 2 ^ 64 ∧
      offset.eval c s.vars = BitVec.ofNat 256 a ∧ a + n ≤ d.stop ∧ buf.Safe c fresh)
    (cont : ∀ w g₁, g.Le g₁ → Sat (k w) g₁ fun code g₂ =>
      Does c code (fun s m => pre s m ∧
        (w.eval c s.vars >>> (256 - 8 * n) = 0 ↔ ∀ i < n, d.bytes (a + i) = 0)) (post g₂)) :
    Sat (d.source.word offset k) g fun code g' => Does c code pre (post g') := by
  cases d with
  | call =>
    refine (cont (.input .calldata offset) g (.refl _)).mono fun _ _ does => does.weaken ?_
    intro s m hp
    obtain ⟨_, fits, atA, ends, _⟩ := eval s m hp
    refine ⟨hp, ?_⟩
    rw [calldataload_eval, atA, toNat_lit (by omega), dataWord_wordOf]
    exact shr_wordOf _ _ _ le
  | mem first last lo hi D n' r₁ r₂ =>
    have later : g.Le {g with nextVar := g.nextVar + 1} :=
      ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩
    refine Sat.bind (Sat.freshVar' (Sat.bind
      ((cont (.var g.nextVar) _ later).mono fun _ _ does => Sat.pure' ?_)))
    intro s m hp
    obtain ⟨ready, fits, atA, ends, safe⟩ := eval s m hp
    obtain ⟨_, _, low, _, held⟩ := ready.held
    have startLe : lo ≤ a := ready.low
    have clear : ∀ cells, c.cells = some cells → cells.hi ≤ a := fun cl found =>
      Nat.le_trans (safe.clear cl found) (by omega)
    have small : a < 2 ^ 256 := by omega
    change a + n ≤ hi at ends
    simp only [Ir.Code.run, atA, toNat_lit small, hit_above clear, Bool.false_eq_true,
      ↓reduceIte]
    refine does _ _ ⟨stable s m _ _ (Nat.le_refl _) hp, ?_⟩
    simp only [Ir.Expr.eval, Ir.Vars.set, ↓reduceIte, loadWord_wordOf, shr_wordOf _ _ _ le]
    exact forall_congr' fun i => forall_congr' fun lt => by rw [held (a + i) (by omega) (by omega)]; rfl

/-- Read and name a word wholly within the payload. -/
theorem namedWord_does (d : Payload c) {post : Lowering → Ir.Outcome → Prop}
    (offset : Ir.Expr) (a f : Nat) (buf : Buffer) (k : Ir.Expr → LowerM Ir.Code)
    (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (vars : d.vars ≤ g.nextVar) (stable : Stable g.nextVar pre)
    (reads : Sim.Reads g.nextVar [offset])
    (eval : ∀ s m, pre s m → d.Ready buf a s m ∧ d.stop < 2 ^ 64 ∧
      offset.eval c s.vars = BitVec.ofNat 256 a ∧ a + 32 ≤ d.stop ∧ buf.Safe c f)
    (cont : ∀ w g₁, g.Le g₁ → Sim.Reads g₁.nextVar [w] →
      Sat (k w) g₁ fun code g₂ => Does c code
        (fun s m => pre s m ∧ w.eval c s.vars = d.word a) (post g₂)) :
    Sat (d.source.word offset fun w => named w k) g fun code g' => Does c code pre (post g') := by
  refine d.model.word offset a _ g pre post vars stable reads (fun s m hp => ?_)
    fun w g₁ le rw => ?_
  · obtain ⟨r, fits, eq, within, safe⟩ := eval s m hp
    exact ⟨r.inv safe fits, eq, Nat.le_trans d.start_le r.low, within⟩
  · refine named_does (Stable.var (stable.mono le.vars) rw _) rw
      fun w' g₂ le₂ rw' => (cont w' g₂ (le.trans le₂) rw').mono fun _ _ does =>
        does.weaken fun _ _ ⟨⟨hp, hw⟩, eq⟩ => ⟨hp, eq.trans hw⟩

/-- The offset guard shared by all dynamic components. -/
theorem offset_does (d : Payload c) {post : Lowering → Ir.Outcome → Prop}
    (head tail : Ir.Expr) (a t f : Nat) (buf : Buffer) (k : LowerM Ir.Code)
    (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (vars : d.vars ≤ g.nextVar) (stable : Stable g.nextVar pre)
    (reads : Sim.Reads g.nextVar [head])
    (eval : ∀ s m, pre s m → d.Ready buf a s m ∧ d.stop < 2 ^ 64 ∧
      head.eval c s.vars = BitVec.ofNat 256 a ∧ tail.eval c s.vars = BitVec.ofNat 256 t ∧
      a + 32 ≤ d.stop ∧ buf.Safe c f)
    (bad : (∃ s m, pre s m) → d.word a ≠ BitVec.ofNat 256 t →
      ∀ g', post g' (.reverted .empty))
    (cont : ∀ g₁, g.Le g₁ → Sat k g₁ fun code g₂ => Does c code
      (fun s m => pre s m ∧ d.word a = BitVec.ofNat 256 t) (post g₂)) :
    Sat (d.source.word head fun offset => do
      let found ← k
      return .branch (.bin .xor offset tail) revertEmpty found)
      g fun code g' => Does c code pre (post g') := by
  refine d.model.word head a _ g pre post vars stable reads (fun s m hp => ?_)
    fun w g₁ le _ => ?_
  · obtain ⟨r, fits, eq, _, within, safe⟩ := eval s m hp
    exact ⟨r.inv safe fits, eq, Nat.le_trans d.start_le r.low, within⟩
  · have check (s m) (hp : pre s m) (eq : w.eval c s.vars = d.word a) :
        (Ir.Expr.bin .xor w tail).eval c s.vars = 0 ↔ d.word a = BitVec.ofNat 256 t := by
      rw [xor_eval, eq, (eval s m hp).2.2.2.1]
    refine check_sat (fun ⟨s, m, ⟨hp, eq⟩, nz⟩ =>
      bad ⟨s, m, hp⟩ (fun same => nz ((check s m hp eq).mpr same))) ?_
    exact (cont _ le).mono fun _ _ does => does.weaken fun s m ⟨⟨hp, eq⟩, z⟩ =>
      ⟨hp, (check s m hp eq).mp z⟩

end Payload
end Omegyu.Compile.Codec
