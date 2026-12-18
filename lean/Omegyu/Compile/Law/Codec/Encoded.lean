import Omegyu.Compile.Law.Codec.Wire
import Omegyu.Compile.Law.Codec.Measure

/-!
# Writing ABI payloads

A tuple of represented arguments is written below the emitter's cells
when static, above them and all live memory when dynamic. The proof uses
the same byte range for a log, return, error or call. It also preserves
the inputs for the continuation in every case.

Isolated copies of the writer and its laws checked unchanged. Reversing
the input words broke `encoded_static`. Starting one byte early, omitting
the selector from the byte count or skipping its store each broke
`encoded_dynamic`. The dynamic proof also rejected bypassing the
size check or measuring without the selector word.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

variable {S : Setting} {τs : List Ty} {pre : Ir.Scope → Ir.Machine → Prop}
  {post : Lowering → Ir.Outcome → Prop} {g : Lowering}
  {ws : List Ir.Expr} {use : Ir.Expr → Ir.Expr → LowerM Ir.Code}

/-- What a consumer of ABI bytes must prove, for any names the writer
allocates. The final scratch bound includes the consumer's own needs. -/
def Consumes (S : Setting) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (data : ByteArray) (use : Ir.Expr → Ir.Expr → LowerM Ir.Code)
    (post : Lowering → Ir.Outcome → Prop) : Prop :=
  ∀ offset size g₁, g.Le g₁ → Sim.Reads g₁.nextVar [offset] → Sim.Reads g₁.nextVar [size] →
    Sat (use offset size) g₁ fun k g₂ =>
      Does S.c k (Prepared S pre offset size data) fun o => g₂.scratch ≤ S.lo → post g₂ o

theorem encoded_dynamic (sel : Option U256) (xs : Values τs)
    (dyn : Values.dynamic τs = true) (oom : AllowsLimits post)
    (stable : Stable g.nextVar pre) (reads : Sim.Reads g.nextVar ws)
    (inputs : ∀ s m, pre s m → Heap S.c S.lo m ∧
      LeavesAll m.memory S.floor m.heap τs xs (ws.map (·.eval S.c s.vars)))
    (cont : Consumes S g pre (wireBytes sel (Values.encode τs xs)) use post) :
    Sat (encoded sel τs ws use) g fun code g' =>
      Does S.c code pre fun o => g'.scratch ≤ S.lo → post g' o := by
  simp only [encoded, dyn, ↓reduceIte]
  let Q (g' : Lowering) (o : Ir.Outcome) := g'.scratch ≤ S.lo → post g' o
  refine outputBuffer_does (S := S) (post := Q) _ _ (measureMembersLaw .abi τs xs) _
    (fun g' d over _ => oom g' d over) stable reads inputs ?_
  intro p g₁ le rp
  let n := sel.toList.length
  let start (u : Nat × List U256) (s : Ir.Scope) (m : Ir.Machine) :=
    pre s m ∧ m.heap = u.1 ∧ ws.map (·.eval S.c s.vars) = u.2 ∧
    p.eval S.c s.vars = BitVec.ofNat 256 m.heap ∧
    (Values.encodable τs n = true ∨ m.heap + 32 * n + 32 * (Values.encode τs xs).length < 2 ^ 64)
  let tagged (u : Nat × List U256) (s : Ir.Scope) (m : Ir.Machine) :=
    ∃ m₀, start u s m₀ ∧ Wrote m₀ m (Within m₀.heap (32 * n)) ∧
      wordsAt m.memory m₀.heap n = sel.toList
  have stable₁ (u) : Stable g₁.nextVar (tagged u) := by
    rintro s m v w hv ⟨m₀, ⟨h, at_, ls, ptr, room⟩, rest⟩
    exact ⟨m₀, ⟨stable.mono le.vars s m₀ v w hv h, at_,
      Stable.evals (reads.mono le.vars) _ s m₀ v w hv ls, Stable.eval rp _ s m₀ v w hv ptr, room⟩, rest⟩
  refine Sat.bind ((Sat.forall (ι := Nat × List U256) (0, []) fun u =>
    encode_does (c := S.c) (post := Q) τs ws (plus p (32 * n)) xs u.2 (u.1 + 32 * n)
      S.floor _ g₁ (tagged u) (stable₁ u) (reads.mono le.vars) (Reads.plus rp _) ?_
      (fun _ size g₂ le₂ rs =>
        (cont _ _ g₂ (le.trans le₂) (Reads.plus (rp.mono le₂.vars) _) (Reads.plus rs _)).mono
          fun _ _ d => d.weaken ?_)).mono fun code _ each => Sat.pure' ?_)
  · rintro small s m₁ ⟨m, ⟨hp, at_, ls, ptr, room⟩, tag, _⟩
    obtain ⟨heap, held⟩ := inputs s m hp
    rw [← ls, ← at_]
    have h : m₁.heap = m.heap := by rw [tag.rest]
    refine ⟨by rw [eval_plus, ptr, ← BitVec.ofNat_add], rfl,
      LeavesAll.wrote tag (fun _ h => h.1) heap.high held, S.cells_le_floor,
      h.symm ▸ heap.top.low, h.symm ▸ heap.high, ?_, ?_⟩
    · rw [h]
      exact Nat.le_add_right _ _
    · rcases room with static | measured
      · exact encoding_fits dyn static small held heap.high
      · exact Nat.lt_trans measured (by decide)
  · refine store_tag sel ?_ ?_
    · rintro s m ⟨hp, ptr, _⟩
      have heap := (inputs s m hp).1
      exact ⟨ptr, heap.high, heap.guarded⟩
    · rintro s m₂ ⟨m, ⟨hp, ptr, room⟩, tag, hd⟩
      exact each (m.heap, ws.map (·.eval S.c s.vars)) s m₂
        ⟨m, ⟨hp, rfl, rfl, ptr, room⟩, tag, hd⟩
  · rintro s m₂ ⟨m₁, ⟨m, ⟨hp, at_, _, ptr, _⟩, tag, hd⟩, w, words, count, fit⟩
    rw [← at_] at w words fit
    exact prepared_dynamic hp (inputs s m hp).1 ptr tag hd w words count fit

theorem encoded_static (sel : Option U256) (xs : Values τs)
    (dyn : Values.dynamic τs = false)
    (inputs : ∀ s m, pre s m → Heap S.c S.lo m ∧
      LeavesAll m.memory S.floor m.heap τs xs (ws.map (·.eval S.c s.vars)))
    (cont : Consumes S g pre (wireBytes sel (Values.encode τs xs)) use post) :
    Sat (encoded sel τs ws use) g fun code g' =>
      Does S.c code pre fun o => g'.scratch ≤ S.lo → post g' o := by
  simp only [encoded, dyn, Bool.false_eq_true, ↓reduceIte]
  refine addressable_bind fun _ _ => ?_
  let extent := 32 * (sel.toList.length + ws.length)
  let g₁ := { g with scratch := max g.scratch extent }
  have le : g.Le g₁ := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left .., rfl⟩
  refine Sat.bind (Sat.reserve' (Sat.bind (Sat.le
    ((cont _ _ g₁ le (Reads.lit _) (Reads.lit _)).mono fun k g₂ d le₂ => Sat.pure' ?_))))
  intro s m hp bound
  obtain ⟨heap, held⟩ := inputs s m hp
  have vals : ws.map (·.eval S.c s.vars) = Values.encode τs xs := by
    rw [Values.encode_of_static _ _ dyn]
    exact encodeAll_of_leaves τs dyn xs _ held
  have length := congrArg List.length vals
  rw [List.length_map] at length
  have room : 32 * (sel.toList.length + ws.length) ≤ S.lo :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans le₂.scratch bound)
  have small := Nat.lt_of_le_of_lt heap.low heap.high
  rw [run_storeWords S.c s _ 0 _ m (by simp only [List.length_append, List.length_map]; omega)
    (fun cells found => by
      have := S.guard cells found
      simp only [List.length_append, List.length_map]
      omega), List.map_append, vals]
  have tag : (sel.toList.map Ir.Expr.lit).map (·.eval S.c s.vars) = sel.toList := by
    simp [Function.comp_def, Ir.Expr.eval]
  rw [tag]
  refine d s _ ?_ bound
  rw [length] at room ⊢
  exact prepared_static hp heap sel _ room

theorem encoded_does (sel : Option U256) (xs : Values τs)
    (oom : AllowsLimits post)
    (stable : Stable g.nextVar pre) (reads : Sim.Reads g.nextVar ws)
    (inputs : ∀ s m, pre s m → Heap S.c S.lo m ∧
      LeavesAll m.memory S.floor m.heap τs xs (ws.map (·.eval S.c s.vars)))
    (cont : Consumes S g pre (wireBytes sel (Values.encode τs xs)) use post) :
    Sat (encoded sel τs ws use) g fun code g' =>
      Does S.c code pre fun o => g'.scratch ≤ S.lo → post g' o := by
  cases dyn : Values.dynamic τs with
  | false => exact encoded_static sel xs dyn inputs cont
  | true => exact encoded_dynamic sel xs dyn oom stable reads inputs cont

end Omegyu.Compile.Codec
