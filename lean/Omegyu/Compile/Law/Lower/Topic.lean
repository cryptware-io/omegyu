import Omegyu.Compile.Law.Lower.Effects
import Omegyu.Compile.Law.Lower.HashSerial

/-!
# One indexed event argument

Integer, address, Boolean, fixed-byte and enum topics are their ABI
words. Compound topics hash their words in place without lengths or offsets.
Strings and bytes hash only the payload, leaving out the length and padding.

In isolated copies, advancing a compound hash by one word broke
`static_topic`. Treating a one-word payload as an enum broke `topic_ok`.
Including the length or padding in a string hash broke `hashText_sat`.
All three unchanged copies checked, including the topic traversal in
`Event.lean`.
-/

namespace Omegyu.Compile.Sim

open LowerM

namespace Setting

variable {S : Setting} {Γ : Pairs Ty.denote Words} {τ : Ty} {v : τ.denote} {ws : List Ir.Expr}

/-- The topic expression denotes the specified word in every environment
made available to the continuation. -/
def TopicOk (S : Setting) (Γ : Pairs Ty.denote Words)
    (emit : (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code) (out : List U256) : Prop :=
  ∀ (g : Lowering) (use : Ir.Expr → LowerM Ir.Code) (P : State → Prop)
    (R : State → Except Failure (S.β × State)), Below Γ g.nextVar →
    (∀ Γ' e g₁, (∀ q ∈ Γ, q ∈ Γ') → g.Le g₁ → Below Γ' g₁.nextVar →
      (∀ ρ m, Env S.c Γ' ρ m S.floor → [e.eval S.c ρ] = out) →
      Sat (use e) g₁ fun code g₂ => S.Runs Γ' g₂.scratch code P R) →
    Sat (emit use) g fun code g' => S.Runs Γ g'.scratch code P R

theorem direct_topic (mem : ⟨τ, v, ws⟩ ∈ Γ) (static : τ.dynamic = false) :
    S.TopicOk Γ (fun use => do use (← oneWord "an indexed event parameter" ws)) (τ.encode v) := by
  intro g use P R below cont
  refine Sat.bind (oneWord_sat fun w same => ?_)
  subst ws
  exact cont Γ w g (fun _ h => h) (.refl _) below fun _ _ env =>
    Codec.encode_of_leaves τ static v _ (env _ mem)

theorem text_topic (mem : ⟨τ, v, ws⟩ ∈ Γ) (x : List UInt8)
    (text : ∀ ρ m, Rep S.c ρ m S.floor τ v ws → Rep S.c ρ m S.floor .bytes x ws) :
    S.TopicOk Γ (hashText "an indexed event parameter" ws)
      [U256.ofBytes (Keccak.hash ⟨x.toArray⟩)] := by
  intro g use P R below cont
  let Γ₁ : Pairs Ty.denote Words := ⟨.bytes, x, ws⟩ :: Γ
  have first : ⟨.bytes, x, ws⟩ ∈ Γ₁ := List.mem_cons_self
  have below₁ : Below Γ₁ g.nextVar := Below.cons (below _ mem) below
  refine (hashText_sat (S := S) (P := P) (R := R) first below₁ ?_).mono
    fun _ _ runs bound s st m env => runs bound s st m (env.cons (text _ _ (env _ mem)))
  intro e g₁ le reads
  refine cont _ e g₁ (fun q h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) le
    (Below.cons reads (below₁.mono le.vars)) ?_
  intro ρ m env
  have eval := Codec.encode_of_leaves .bytes32 rfl _ _ (env _ List.mem_cons_self)
  simp [Ty.encode] at eval
  rw [eval]
  exact congrArg (fun x => [x]) (BitVec.setWidth_eq _)

theorem static_topic (mem : ⟨τ, v, ws⟩ ∈ Γ) (static : τ.dynamic = false) :
    S.TopicOk Γ (hashTopic τ ws) [U256.ofBytes (Keccak.hash (wordBytes (τ.inPlace v)))] := by
  intro g use P R below cont
  have dyn : Values.dynamic [τ] = false := by simp [Values.dynamic, static]
  have each : Each Γ [τ] [ws] (v, ()) := .cons mem .nil
  have same : Values.encode [τ] (v, ()) = τ.inPlace v := by
    rw [Values.encode_of_static _ _ dyn, Codec.inPlace_static τ static]
    simp [Values.words]
  simp only [hashTopic, static, Bool.false_eq_true, ↓reduceIte]
  have flatten : [ws].flatten = ws := by simp
  rw [← flatten]
  refine encoded_sat each below ?_
  intro offset size g₁ le _ _
  let digest := U256.ofBytes (Keccak.hash (wordBytes (τ.inPlace v)))
  let Γ₁ : Pairs Ty.denote Words := ⟨.u256, digest, [.var g₁.nextVar]⟩ :: Γ
  refine Sat.bind (Sat.freshVar_le fun g₂ le₂ next => Sat.bind
    ((cont Γ₁ (.var g₁.nextVar) g₂ (fun _ h => List.mem_cons_of_mem _ h) (le.trans le₂)
      (Below.cons (Reads.var (by rw [next]; exact Nat.lt_succ_self _))
        (below.mono (le.trans le₂).vars)) ?_).mono fun _ _ runs => Sat.pure' ?_))
  · intro ρ m env
    rw [env.word rfl List.mem_cons_self, wordOf_u256]
  · rintro bound s st m env heap world hold scope ⟨miss, bytes⟩
    rw [same] at bytes
    simp only [Ir.Code.run, miss, Bool.false_eq_true, ↓reduceIte, bytes]
    refine runs bound _ st m ?_ heap world hold scope
    have held := (env.fresh (below.mono le.vars) (τ := .u256) rfl digest)
    rw [wordOf_u256] at held
    exact held

theorem compound_topic (mem : ⟨τ, v, ws⟩ ∈ Γ) :
    S.TopicOk Γ (hashTopic τ ws) [keccakWords (τ.inPlace v)] := by
  cases dyn : τ.dynamic
  · exact static_topic mem dyn
  intro g use P R below cont
  simp only [hashTopic, dyn, ↓reduceIte]
  refine hashSerial_sat (suffix := []) mem dyn (fun _ _ _ => rfl) below ?_
  intro g₁ le
  simp only [Option.isSome_none, Codec.serialWords, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  refine cont _ _ _ (fun _ h => List.mem_cons_of_mem _ h) (le.trans (le_fresh g₁))
    (Below.cons (Reads.var (Nat.lt_succ_self _)) (below.mono (le.trans (le_fresh g₁)).vars)) ?_
  intro ρ m env
  rw [env.word rfl List.mem_cons_self, wordOf_u256]

theorem topic_ok (mem : ⟨τ, v, ws⟩ ∈ Γ) :
    S.TopicOk Γ (topic τ ws) (τ.topic v) := by
  cases τ with
  | bytes | string => exact text_topic mem v (fun _ _ h => h)
  | uint _ | int _ | address | bool | fixed _ => exact direct_topic mem rfl
  | array _ | wide _ | tuple _ _ | vector _ _ _ => exact compound_topic mem
  | sum τs ns l =>
    unfold topic
    by_cases enum : Values.size τs = 0
    · simp only [Ty.topic, enum, ↓reduceIte]
      have static : Values.dynamic τs = false := by
        cases h : Values.dynamic τs
        · rfl
        · have := Codec.Values.size_pos τs h
          omega
      exact direct_topic mem static
    · simp only [Ty.topic, enum, ↓reduceIte]
      exact compound_topic mem

end Setting

end Omegyu.Compile.Sim
