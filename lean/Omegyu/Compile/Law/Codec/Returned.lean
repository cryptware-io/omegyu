import Omegyu.Compile.Law.Codec.Encoded
import Omegyu.Compile.Law.Lower.Place

/-!
# Returning an ABI result

An empty representation is necessarily static and encodes no bytes.
All other results use the common tuple writer without a selector.
Returning exactly 32 bytes broke `returned_ok` in an isolated copy.
The unchanged copy checked.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

theorem returned_ok {S : Setting} {τ : Ty}
    (Γ : Pairs Ty.denote Words) (g : Lowering) :
    S.call.UseOk Γ g (returned τ) (fun _ _ => True)
      fun v st => .ok (wordBytes (Values.encode [τ] (v, ())), st) := by
  intro ws g₁ _ reads
  refine Sat.forall (someOf τ) fun v => ?_
  unfold returned
  split
  · refine Sat.pure' fun _ s st m env _ world _ _ => ?_
    have rep : Rep S.c s.vars m S.floor τ v ws := env _ List.mem_cons_self
    have len := Sim.Leaves.length τ v _ rep
    have empty : ws = [] := List.isEmpty_iff.mp (by assumption)
    rw [List.length_map, empty] at len
    have static : τ.dynamic = false := by
      cases h : τ.dynamic
      · rfl
      · have := Ty.size_pos τ h
        simp only [List.length_nil] at len
        omega
    have all : Values.dynamic [τ] = false := by simp [Values.dynamic, static]
    have none : τ.encode v = [] := by
      apply List.length_eq_zero_iff.mp
      rw [Ty.length_encode τ v static, ← len]
      rfl
    simp only [Ir.Code.run, Values.encode_of_static _ _ all, Values.words, none]
    exact .inr ⟨rfl, world⟩
  · let pre (st : State) (s : Ir.Scope) (m : Ir.Machine) :=
      Rep S.c s.vars m S.floor τ v ws ∧ Heap S.c S.lo m ∧ Sim.World S.l S.used S.models st m
    let post (st : State) (_ : Lowering) (o : Ir.Outcome) :=
      Final S.call.ok o (.ok (wordBytes (Values.encode [τ] (v, ())), st))
    refine (Sat.forall (default : State) fun st =>
      encoded_does (S := S) (τs := [τ]) (pre := pre st) (post := post st)
        none (v, ()) (fun _ _ exceeds => .inl exceeds) ?_ reads ?_ ?_).mono
      fun _ _ runs bound s st m env heap world _ _ =>
        runs st s m ⟨env _ List.mem_cons_self, heap, world⟩ bound
    · rintro s m i w le ⟨rep, rest⟩
      refine ⟨?_, rest⟩
      unfold Rep
      rw [reads.eval_set S.c s.vars le w]
      exact rep
    · rintro s m ⟨rep, heap, _⟩
      have len := Sim.Leaves.length τ v _ rep
      refine ⟨heap, ?_⟩
      let ls := ws.map (·.eval S.c s.vars)
      change Leaves _ _ _ τ v (ls.take τ.size) ∧ LeavesAll _ _ _ [] () (ls.drop τ.size)
      rw [← len, List.take_length, List.drop_length]
      exact ⟨rep, rfl⟩
    · intro offset size g₂ _ _ _
      refine Sat.pure' ?_
      rintro s m ⟨⟨m₀, ⟨_, _, world⟩, rest, _⟩, miss, data⟩ _
      simp only [Ir.Code.run, miss, Bool.false_eq_true, ↓reduceIte, data, post]
      rw [rest]
      exact .inr ⟨rfl, world.machine rfl rfl rfl rfl rfl⟩

end Omegyu.Compile.Codec
