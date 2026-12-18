import Omegyu.Compile.Law.Codec.All

/-!
# Decoding ABI values from memory

The memory source borrows validated spans of its input and allocates
fresh space for arrays of dynamic values. The input may start at any
address above the guarded cells and end at any byte below 2^64.

Mutation check. Advancing the start of the memory source by one byte
breaks the application of the shared decoder law.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- Given a resident input, decoding either exhausts memory, rejects data
that `Values.read` rejects, or hands the continuation exactly the values
read. The continuation retains any invariant stable under fresh variables
and heap growth. -/
theorem decode_memory {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop}
    (τs : List Ty) (data : ByteArray) (lo : Nat) (start stop : Ir.Expr)
    (use : List (List Ir.Expr) → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop) (stable : Stable g.nextVar pre) (grows : GrowStable pre)
    (rs : Sim.Reads g.nextVar [start]) (rz : Sim.Reads g.nextVar [stop])
    (eval : ∀ s m, pre s m → start.eval c s.vars = BitVec.ofNat 256 lo ∧
      stop.eval c s.vars = BitVec.ofNat 256 (lo + data.size) ∧ Holds m.memory lo data ∧
      Heap c (lo + data.size) m ∧ (∀ cl, c.cells = some cl → cl.hi ≤ lo))
    (bad : (∃ s m, pre s m) → Values.read τs data 0 = none → ∀ g', post g' (.reverted .empty))
    (oom : ∀ g', Sim.AllowsLimit (post g'))
    (cont : ∀ ess g₁, g.Le g₁ → (∀ es ∈ ess, Sim.Reads g₁.nextVar es) →
      ess.length = τs.length →
      Sat (use ess) g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
        ∃ vs, Values.read τs data 0 = some vs ∧ Sim.Env c (pairsOf τs ess vs) s.vars m lo)
          (post g₂)) :
    Sat (decode (memory start stop) τs start use) g fun code g' => Does c code pre (post g') := by
  by_cases fits : 32 * Values.size τs < 2 ^ 64
  case neg => exact decode_refused fits
  cases small : Values.small τs
  case false => exact decode_unsmall small
  let D : Ir.Memory := fun i => dataByte data (i - lo)
  let d : Payload c := .mem start stop lo (lo + data.size) D g.nextVar rs rz
  let buf : Buffer := ⟨lo, lo + data.size⟩
  have held : Holds D lo data := by
    intro i lt
    simp [D, dataByte, List.getD_eq_getElem?_getD, lt]
    rfl
  have bounds {s m} (hp : pre s m) : lo + data.size < 2 ^ 64 := by
    have heap := (eval s m hp).2.2.2.1
    exact Nat.lt_of_le_of_lt heap.low heap.high
  have agree {s m} (hp : pre s m) (vs : Values τs) :
      Values.read τs data 0 = some vs ↔ d.LaysAll lo τs vs 0 (32 * Values.headSize τs) := by
    have := bounds hp
    refine read_lay τs small data 0 (Nat.zero_le _) (by omega) d.word lo (lo + data.size)
      rfl (fun i hi => ?_) vs
    rw [Nat.zero_add, d.word_eq]
    exact (loadWord_wordOf D _).symm.trans (loadWord_holds held (by omega))
  refine decode_all d start (lo + data.size) buf τs (fun τ _ => componentLaw τ)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 32 (Values.headSize_le_size τs)) fits)
    use g pre (Nat.le_refl _) rs stable grows (fun s m hp => ?_) ?_ oom ?_
  · obtain ⟨at_, ends, bytes, heap, clear⟩ := eval s m hp
    refine ⟨bounds hp, ⟨Nat.le_refl _, Nat.le_add_right lo data.size, at_, ends,
      Nat.le_refl _, Nat.le_refl _, ?_⟩, at_, heap, Nat.le_add_right lo data.size,
      Nat.le_refl _, clear⟩
    intro i low high
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le low
    exact (bytes j (by omega)).trans (held j (by omega)).symm
  · rintro ⟨s, m, hp⟩ no
    refine bad ⟨s, m, hp⟩ ?_
    cases found : Values.read τs data 0 with
    | none => rfl
    | some vs => exact absurd ⟨vs, (agree hp vs).mp found⟩ no
  · intro ess g₁ le reads len
    exact (cont ess g₁ le reads len).mono fun k g₂ does => does.weaken
      fun _ _ ⟨hp, vs, lay, env⟩ => ⟨hp, vs, (agree hp vs).mpr lay, env⟩

end Omegyu.Compile.Codec
