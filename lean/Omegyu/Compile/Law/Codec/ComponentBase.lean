import Omegyu.Compile.Law.Codec.Component

/-!
# Static components and byte strings

`componentLaw_static`: `ComponentLaw` of a static type, from
`component_does`; `componentLaw_text`: of a byte string, from
`string_does`.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- A static component is read as its words. -/
theorem componentLaw_static (τ : Ty) (static : τ.dynamic = false) : ComponentLaw τ := by
  intro c post d base head tail b h t fence buf use g pre vars small stable _ _ readsHead readsTail eval bad
    _ cont
  have heads : τ.headSize = τ.size := by simp [Ty.headSize, static]
  refine component_does d.model τ static small base head tail (b + h) use g pre
    vars stable readsHead (fun s m hp => ?_)
    (fun ex no => bad ex fun ⟨x, lay⟩ => no ⟨x, (lay_static static x h t).mp lay⟩) ?_
  · obtain ⟨size, ready, _, at_, _, within, _, _, safe⟩ := eval s m hp
    rw [heads] at within
    exact ⟨ready.inv safe size, at_, Nat.le_trans d.start_le (Nat.le_trans ready.low
      (Nat.le_add_right _ _)), within⟩
  · intro es g₁ le₁ readsEs
    refine (cont es tail g₁ le₁ readsEs (readsTail.mono le₁.vars)).mono fun k g₂ does =>
      does.weaken fun s m ⟨hp, v, words, at_⟩ => ⟨hp, v, (lay_static static v h t).mpr words, ?_⟩
    obtain ⟨_, _, _, _, ends, _, ends', _⟩ := eval s m hp
    refine ⟨?_, ?_, ?_⟩
    · intro M _
      show Leaves M _ _ τ v _
      rw [at_]
      exact leaves_encode τ static (τ.tagsFit_of_small small) v
    · rw [tailWords_static static]; omega
    · rw [tailWords_static static, Nat.mul_zero, Nat.add_zero]; exact ends

/-- A byte string can be borrowed from the input or freshly allocated. -/
theorem componentLaw_text : (τ : Ty) → (τ = .bytes ∨ τ = .string) → ComponentLaw τ := by
  rintro τ (rfl | rfl)
  all_goals
    intro c post d base head tail b h t fence buf use g pre vars _ stable grows rb rh rt eval
      bad oom cont
    have text (x : List UInt8) : Texted d.word d.stop (b + t) x ↔
        TextOk d.bytes (b + t) d.stop x := by
      rw [show d.word = wordOf d.bytes from funext d.word_eq]
      rfl
    refine string_does d base head tail b h t fence buf use g pre vars stable grows rb rh rt
      eval (fun ex no => bad ex fun ⟨x, first, ok⟩ => no ⟨first, x, (text x).mp ok⟩)
      oom fun p t' g₁ le₁ readsP readsT => ?_
    refine (cont [p] t' g₁ le₁ readsP readsT).mono fun k g₂ does =>
      does.weaken fun s m ⟨hp, first, v, ok, inMemory, at_⟩ => ?_
    have ends := ok.2
    refine ⟨hp, v, ⟨first, (text _).mpr ok⟩,
      fun M h => ⟨_, rfl, inMemory M h⟩, ?_, ?_⟩
    · simp only [tailWords, Ty.dynamic, Ty.abi, Ty.encode, ite_true, List.length_cons,
        Bytes.length_pack]
      simp only [chunks] at ends
      omega
    · simp only [at_, tailWords, Ty.dynamic, Ty.abi, Ty.encode, ite_true, List.length_cons,
        Bytes.length_pack]
      congr 1

end Omegyu.Compile.Codec
