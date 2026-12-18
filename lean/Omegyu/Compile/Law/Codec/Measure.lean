import Omegyu.Compile.Law.Codec.MeasureSequence

/-!
# Measuring a represented value

The ABI counts a component's head and tail together. Mapping keys
include lengths but no offsets. Indexed event arguments omit both.
The proof follows the type and counts every occurrence of a pointer.

On isolated copies of the pass and its laws, the controls checked.
Each row lists well-typed mutations rejected by the corresponding law.

| Change | Rejected by |
|---|---|
| Continue on overflow, or allow a literal of 2^256 bytes | `advance_does`, `advanceWords_does` |
| Read the next word as the length | `measure_buffer` |
| Omit an ABI header word or count the topic length | `Format.array_words`, `measureLaw` |
| Use the old cursor or increase the element stride | `measure_dynamic_array` |
| Skip two leaves for a sum or reuse the first field | `measure_sum`, `measure_cons` |
| Measure an extra element of a vector | `measure_vector` |
| Reverse the static test or omit the extra words | `checkOutput_does` |
| Pass zero extra words when checking the allocated buffer | `outputBuffer_does` |

Raising the literal cutoff by one byte still checked. The runtime
addition check rejects that size before continuing.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

mutual
/-- The cursor covers exactly one component in the requested encoding. -/
theorem measureLaw (fmt : Format) : (a : Ty) → MeasureLaw fmt a
  | .tuple ts _ => measure_tuple (measureMembersLaw fmt ts)
  | .sum ts _ _ => measure_sum (measureMembersLaw fmt ts)
  | .vector a _ _ => measure_vector (measureLaw fmt a)
  | .array a => measure_array (measureLaw fmt a)
  | .bytes | .string => by
    intro x
    refine (measure_text fmt x).adjust fun _ _ _ _ h => ⟨h, ?_⟩
    cases fmt <;> simp [Format.words, Format.header, Ty.headSize, Ty.dynamic, tailWords,
      length_abi_bytes, length_abi_string, Ty.encode, Ty.inPlace, Bytes.length_pack, chunks] <;>
      omega
  | .uint _ | .int _ | .address | .bool | .fixed _ | .wide _ => by
    intro x
    rw [Format.static_words _ rfl]
    exact Measures.fixed _ _

/-- The end of the measurement includes all heads and tails of the tuple. -/
theorem measureMembersLaw (fmt : Format) : (ts : List Ty) → MeasureMembersLaw fmt ts
  | [] => measure_nil
  | a :: ts => measure_cons (measureLaw fmt a) (measureMembersLaw fmt ts)
end


/-- The continuation can use a type bound or the actual end address.
Neither path changes the machine or the previously bound variables. -/
theorem checkOutput_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop}
    {pre : Ir.Scope → Ir.Machine → Prop} {g : Lowering} {base : Ir.Expr}
    {f : Measure} {held : Representation} {N : Nat} {ws : List Ir.Expr}
    {k : LowerM Ir.Code} (bounded : Bool) (extra lo : Nat) (law : Measures f held N)
    (oom : AllowsLimits post) (stable : Stable g.nextVar pre)
    (reads : Sim.Reads g.nextVar ws) (dest : Sim.Reads g.nextVar [base])
    (eval : ∀ s m, pre s m → base.eval c s.vars = BitVec.ofNat 256 m.heap ∧
      m.heap < 2 ^ 64 ∧ held m.memory lo m.heap (ws.map (·.eval c s.vars)) ∧
      (∀ cell, c.cells = some cell → cell.hi ≤ lo))
    (cont : ∀ g₁, g.Le g₁ → Sat k g₁ fun code g₂ =>
      Does c code (fun s m => pre s m ∧
        (bounded = true ∨ m.heap + 32 * extra + 32 * N < 2 ^ 64)) (post g₂)) :
    Sat (checkOutput bounded base extra (f ws) k) g fun code g' =>
      Does c code pre (post g') := by
  unfold checkOutput
  split
  · next fits =>
    exact (cont g (.refl _)).mono fun _ _ d => d.weaken fun _ _ hp => ⟨hp, .inl fits⟩
  let input (u : Nat × List U256) (s : Ir.Scope) (m : Ir.Machine) :=
    pre s m ∧ m.heap = u.1 ∧ ws.map (·.eval c s.vars) = u.2
  have st (u) : Stable g.nextVar (input u) := by
    rintro s m v w le ⟨hp, heap, words⟩
    exact ⟨stable s m v w le hp, heap, Stable.evals reads _ s m v w le words⟩
  refine (Sat.forall (ι := Nat × List U256) (0, []) fun u =>
    advanceWords_does (B := u.1) extra oom (st u) dest ?_ ?_).mono
    fun _ _ each s m hp => each (m.heap, ws.map (·.eval c s.vars)) s m ⟨hp, rfl, rfl⟩
  · rintro s m ⟨hp, heap, _⟩
    rw [← heap]
    exact ⟨(eval s m hp).1, (eval s m hp).2.1⟩
  · intro start g₁ le r
    refine law ws start u.2 (u.1 + 32 * extra) lo _ g₁ _ oom
      (Measured.stable ((st u).mono le.vars) r) (reads.mono le.vars) r ?_ ?_
    · rintro s m ⟨⟨hp, _, vals⟩, high, pos⟩
      obtain ⟨_, _, value, clear⟩ := eval s m hp
      exact ⟨pos, high, vals, vals ▸ value, clear⟩
    · intro stop g₂ le₂ _
      refine (cont g₂ (le.trans le₂)).mono fun _ _ d => d.weaken ?_
      rintro s m ⟨⟨⟨hp, heap, _⟩, _⟩, high, _⟩
      exact ⟨hp, .inr (by rw [heap]; exact high)⟩

/-- Both output writers start at the heap without growing it. The
measurement and the subsequent writer see the same pointers and data. -/
theorem outputBuffer_does {S : Setting} {post : Lowering → Ir.Outcome → Prop}
    {pre : Ir.Scope → Ir.Machine → Prop} {g : Lowering} {f : Measure}
    {held : Representation} {N : Nat} {ws : List Ir.Expr}
    (bounded : Bool) (extra : Nat) (law : Measures f held N) (k : Ir.Expr → LowerM Ir.Code)
    (oom : AllowsLimits post) (stable : Stable g.nextVar pre) (reads : Sim.Reads g.nextVar ws)
    (inputs : ∀ s m, pre s m → Heap S.c S.lo m ∧
      held m.memory S.floor m.heap (ws.map (·.eval S.c s.vars)))
    (cont : ∀ p g₁, g.Le g₁ → Sim.Reads g₁.nextVar [p] →
      Sat (k p) g₁ fun code g₂ => Does S.c code (fun s m =>
        pre s m ∧ p.eval S.c s.vars = BitVec.ofNat 256 m.heap ∧
        (bounded = true ∨ m.heap + 32 * extra + 32 * N < 2 ^ 64)) (post g₂)) :
    Sat (allocate (lit 0) fun p => checkOutput bounded p extra (f ws) (k p)) g
      fun code g' => Does S.c code pre (post g') := by
  refine allocate_does (post := post) _ 0 S.lo _ g pre stable (Reads.lit _)
    (fun s m hp => ⟨rfl, rfl, by decide, (inputs s m hp).1⟩)
    (fun _ _ _ exceeds g => oom g _ exceeds) ?_
  intro p g₁ le rp
  let start (s : Ir.Scope) (m : Ir.Machine) :=
    pre s m ∧ p.eval S.c s.vars = BitVec.ofNat 256 m.heap
  have st : Stable g₁.nextVar start := by
    rintro s m v w hv ⟨hp, ptr⟩
    exact ⟨stable.mono le.vars s m v w hv hp, Stable.eval rp _ s m v w hv ptr⟩
  refine (checkOutput_does (c := S.c) bounded extra S.floor law oom st
    (reads.mono le.vars) rp ?_ ?_).mono fun _ _ d => d.weaken ?_
  · rintro s m ⟨hp, ptr⟩
    obtain ⟨heap, valid⟩ := inputs s m hp
    exact ⟨ptr, heap.high, valid, S.cells_le_floor⟩
  · intro g₂ le₂
    exact (cont p g₂ (le.trans le₂) (rp.mono le₂.vars)).mono fun _ _ d =>
      d.weaken fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩
  · rintro s m ⟨m₀, hp, _, grown, same, ptr, top⟩
    have eq := grown.rest
    rw [same, top, Nat.add_zero] at eq
    subst m
    exact ⟨hp, ptr⟩
end Omegyu.Compile.Codec
