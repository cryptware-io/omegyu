import Omegyu.Compile.Law.Codec.Load
import Omegyu.Compile.Law.Lower.Stmt

/-!
# Joining branches inside a buffer operation

The two paths of a reader or writer can finish with distinct machines.
The continuation needs only a relation between the starting machine,
the returned words and the new machine. This permits a join inside a
loop while the partially written buffer is still under construction.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

theorem Stable.bind {n : Nat} {pre : Ir.Scope → Ir.Machine → Prop} (stable : Stable n pre)
    (s : Ir.Scope) (m : Ir.Machine) (h : pre s m) :
    ∀ (vs : List Ir.Var) (ws : List U256), (∀ v ∈ vs, n ≤ v) →
      pre { s with vars := s.vars.bind vs ws } m := by
  intro vs
  induction vs generalizing s with
  | nil => intro ws _; exact h
  | cons v vs ih =>
    intro ws above
    exact ih _ (stable s m v (ws.headD 0) (above v List.mem_cons_self) h) ws.tail
      fun _ mem => above _ (List.mem_cons_of_mem _ mem)

/-- The installed target accepts the advertised words and machine.
The original precondition still holds with the old join table. -/
def Joined (pre : Ir.Scope → Ir.Machine → Prop) (j : Ir.Join) (n : Nat)
    (out : Ir.Machine → List U256 → Ir.Machine → Prop) (Q : Ir.Outcome → Prop)
    (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  (∃ old, pre {s with joins := old} m) ∧
    ∀ ws m', ws.length = n → out m ws m' → Q (s.joins j ws m')

theorem Joined.stable {pre : Ir.Scope → Ir.Machine → Prop} {k j n : Nat} {out Q}
    (stable : Stable k pre) : Stable k (Joined pre j n out Q) := by
  rintro s m v w le ⟨⟨old, hp⟩, target⟩
  exact ⟨⟨old, stable _ _ _ _ le hp⟩, target⟩

/-- Code that jumps to the join with the right result continues with
that result, even if the compiler inlines the continuation. -/
theorem merge_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop}
    (n : Nat) (use : Use) (paths : Use → Bool → LowerM Ir.Code)
    (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop) (stable : Stable g.nextVar pre)
    (out : Ir.Machine → List U256 → Ir.Machine → Prop)
    (cont : ∀ ws g₁, g.Le g₁ → Reads g₁.nextVar ws → ws.length = n →
      Sat (use ws) g₁ fun code g₂ => ∀ g', g₂.Le g' →
        Does c code (fun s m => ∃ m₀, pre s m₀ ∧ out m₀ (ws.map (·.eval c s.vars)) m) (post g'))
    (arms : ∀ j g₁, g.Le g₁ → Sat (paths (fun ws => pure (.jump j ws)) true) g₁
      fun code g₂ => Does c code (Joined pre j n out (post g₂)) (post g₂)) :
    Sat (merge n use false paths) g fun code g' => Does c code pre (post g') := by
  unfold merge
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Sat.bind (Sim.Sat.freshVars_le (k := n) fun g₁ le₁ grew => ?_)
  have reads : Reads g₁.nextVar ((List.range' g.nextVar n).map .var) := by
    rw [grew]
    exact reads_range _ _
  refine Sat.bind ((sat_withLe (cont _ _ le₁ reads (by simp))).mono
    fun body g₂ ⟨le₂, bodyOk⟩ => ?_)
  refine Sat.bind (Sat.freshJoin' ?_)
  have le₃ : g₂.Le { g₂ with nextJoin := g₂.nextJoin + 1 } :=
    ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_refl _, rfl⟩
  refine Sat.bind ((sat_withLe (arms _ _ (le₁.trans (le₂.trans le₃)))).mono
    fun scope g₄ ⟨le₄, scopeOk⟩ => Sat.pure' ?_)
  intro s m hp
  rw [Inline.run_merged]
  simp only [Ir.Code.run]
  refine scopeOk _ m ⟨⟨s.joins, hp⟩, ?_⟩
  intro ws m' len done
  simp only [↓reduceIte]
  refine bodyOk g₄ (le₃.trans le₄) _ _ ⟨m, stable.bind s m hp _ ws
    (fun v mem => (List.mem_range'_1.mp mem).1), ?_⟩
  simp only [List.map_map]
  change out m ((List.range' g.nextVar n).map (s.vars.bind (List.range' g.nextVar n) ws)) m'
  rw [map_bound _ List.nodup_range' (by simpa using len)]
  exact done

end Omegyu.Compile.Codec
