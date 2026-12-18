import Omegyu.Compile.Law.Codec.PutDynamic

/-!
# The ABI encoder

The top level and nested tuples use the same writer. The encoder
reserves the full head and places the tails immediately after it.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- The encoder changes only the output buffer, writes the ABI words in
order and passes the exact byte count to the continuation. -/
def WroteEncoding (c : Ir.Context) (pre : Ir.Scope → Ir.Machine → Prop) (B : Nat)
    (out : List U256) (size : Ir.Expr) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  ∃ m₀, pre s m₀ ∧ Wrote m₀ m (Within B (32 * out.length)) ∧
    wordsAt m.memory B out.length = out ∧
    size.eval c s.vars = BitVec.ofNat 256 (32 * out.length) ∧ B + 32 * out.length < 2 ^ 256

/-- The encoder for any list of ABI types. Its input lies below the heap
and outside the guarded cells, and its output fits above the heap. -/
theorem encode_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop}
    (τs : List Ty) (ws : List Ir.Expr) (base : Ir.Expr)
    (xs : Values τs) (ls : List U256) (B lo : Nat)
    (use : Ir.Expr → LowerM Ir.Code) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (stable : Stable g.nextVar pre) (reads : Sim.Reads g.nextVar ws)
    (rb : Sim.Reads g.nextVar [base])
    (eval : Values.small τs = true → ∀ s m, pre s m → base.eval c s.vars = BitVec.ofNat 256 B ∧
      ws.map (·.eval c s.vars) = ls ∧
      LeavesAll m.memory lo m.heap τs xs ls ∧
      (∀ cells, c.cells = some cells → cells.hi ≤ lo) ∧ lo ≤ m.heap ∧ m.heap < 2 ^ 64 ∧
      m.heap ≤ B ∧ B + 32 * (Values.encode τs xs).length < 2 ^ 256)
    (cont : Values.small τs = true → ∀ size g₁, g.Le g₁ → Sim.Reads g₁.nextVar [size] →
      Sat (use size) g₁ fun k g₂ => Does c k
        (WroteEncoding c pre B (Values.encode τs xs) size) (post g₂)) :
    Sat (encode τs ws base use) g fun code g' => Does c code pre (post g') := by
  unfold encode
  refine addressable_bind fun small _ => ?_
  refine membersPutLaw _ _ base _ xs ls B 0 (Values.headSize τs) lo use g pre small stable
    reads rb (Reads.lit _) (fun s m hp => ?_) fun size g₁ le rs =>
      (cont small size g₁ le rs).mono fun _ _ does => does.weaken ?_
  · obtain ⟨atB, words, held, clear, low, high, above, fits⟩ := eval small s m hp
    rw [Values.encode, List.length_append, length_heads] at fits
    exact ⟨atB, eval_lit _ _ _, words, held, clear, low, high, above, by omega, by omega⟩
  · rintro s m ⟨m₀, hp, w, hd, tl, at_⟩
    simp only [WroteEncoding, Values.encode, List.length_append, length_heads, Nat.add_zero] at w hd ⊢
    refine ⟨m₀, hp, w.mono (fun i r => by unfold Spans Within at r; unfold Within; omega),
      by rw [wordsAt_append, hd, tl], by rw [at_, Nat.mul_add], ?_⟩
    have fits := (eval small s m₀ hp).2.2.2.2.2.2.2
    simpa only [Values.encode, List.length_append, length_heads] using fits

end Omegyu.Compile.Codec
