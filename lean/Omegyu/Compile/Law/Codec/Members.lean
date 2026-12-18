import Omegyu.Compile.Law.Codec.LayUnique

/-!
# The members of a tuple

`membersLaw_nil`, `membersLaw_cons`: `MembersLaw` of the components of a
tuple, each by its own `ComponentLaw`.  Where the data holds no first
member, the code reverts; where it holds one, it holds that one only
(`lay_unique`), so the rest are read from where its tail ends.
`leaves_length`: the leaves of a value of a type the codec takes are as
many as the type's words.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

mutual
/-- The leaves of a value are as many as its type's words. -/
theorem leaves_length {M : Ir.Memory} {lo heap : Nat} :
    (τ : Ty) → τ.small = true → (v : τ.denote) → (ws : List U256) →
      Leaves M lo heap τ v ws → ws.length = τ.size
  | .tuple τs _, small, vs, ws, leaves => by
    simp only [Ty.small, Bool.and_eq_true] at small
    exact leavesAll_length τs small.2 vs ws leaves
  | .vector a n _, _, _, ws, leaves => by
    simp only [Leaves] at leaves
    simpa only [Ty.size] using leaves.1
  | .sum τs _ _, small, v, ws, leaves => by
    simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
    simp only [Leaves] at leaves
    cases ws with
    | nil => simp at leaves
    | cons w rest =>
      have each := leavesAll_length τs small.2 _ rest leaves.2
      simp only [Ty.size, Ty.tagWords, Nat.div_eq_of_lt small.1.1, List.length_cons, each]
      omega
  | .bytes, _, _, _, leaves | .string, _, _, _, leaves | .array _, _, _, _, leaves => by
    obtain ⟨p, rfl, _⟩ := leaves
    rfl
  | .uint _, _, v, ws, leaves | .int _, _, v, ws, leaves
  | .wide _, _, v, ws, leaves | .address, _, v, ws, leaves
  | .bool, _, v, ws, leaves | .fixed _, _, v, ws, leaves => by
    simp only [Leaves] at leaves
    subst leaves
    exact Ty.length_encode _ v rfl
/-- `leaves_length` of the members of a tuple. -/
theorem leavesAll_length {M : Ir.Memory} {lo heap : Nat} :
    (τs : List Ty) → Values.small τs = true → (vs : Values τs) → (ws : List U256) →
      LeavesAll M lo heap τs vs ws → ws.length = Values.size τs
  | [], _, _, ws, leaves => by
    simp only [LeavesAll] at leaves
    subst leaves
    rfl
  | τ :: τs, small, (x, xs), ws, leaves => by
    obtain ⟨small, smallRest⟩ := Values.small_cons.mp small
    simp only [LeavesAll] at leaves
    have first := leaves_length τ small x _ leaves.1
    have rest := leavesAll_length τs smallRest xs _ leaves.2
    simp only [List.length_take, List.length_drop] at first rest
    simp only [Values.size]
    omega
end

/-- The leaves of the members of a tuple, the first's then the others'. -/
theorem leavesAll_append {M : Ir.Memory} {lo heap : Nat} {τ : Ty} {τs : List Ty} {x : τ.denote}
    {xs : Values τs} {ws ws' : List U256} (len : ws.length = τ.size) :
    LeavesAll M lo heap (τ :: τs) (x, xs) (ws ++ ws') ↔
      Leaves M lo heap τ x ws ∧ LeavesAll M lo heap τs xs ws' := by
  simp only [LeavesAll, List.take_left' len, List.drop_left' len]

theorem Reads.append {n : Nat} {ws ws' : List Ir.Expr} (r : Sim.Reads n ws)
    (r' : Sim.Reads n ws') : Sim.Reads n (ws ++ ws') :=
  fun e mem => (List.mem_append.mp mem).elim (r e) (r' e)

/-- The leaves of a value in memory survive setting a variable they do not
read. -/
theorem Decoded.set {buf : Buffer} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine} {lo n : Nat} {τ : Ty}
    {x : τ.denote} {ws : List Ir.Expr} (reads : Sim.Reads n ws) {v : Nat} (le : n ≤ v)
    (w : U256) (rep : Decoded buf c s.vars m lo τ x ws) :
    Decoded buf c (s.vars.set v w) m lo τ x ws := by
  unfold Decoded at rep ⊢
  rw [reads.eval_set c s.vars le w]
  exact rep

/-- No member: the code goes on where the tail is. -/
theorem membersLaw_nil : MembersLaw [] := by
  intro c post d base tail b h t fence buf use g pre _ _ _ _ _ readsTail eval _ _ cont
  simp only [members]
  refine (cont [] tail g (.refl g) (fun _ mem => by cases mem) readsTail).mono fun k g₂ does =>
    does.weaken fun s m hp => ?_
  obtain ⟨_, _, _, at_, _, ends, _⟩ := eval s m hp
  exact ⟨hp, (), ends, fun _ _ => rfl, by simp only [tailsAll]; omega,
    by simp only [tailsAll]; exact at_⟩

/-- The members of a tuple are read in turn: the first by its own law, the
others from where its tail ends. -/
theorem membersLaw_cons (τ : Ty) (τs : List Ty) (ih : ComponentLaw τ)
    (rest : MembersLaw τs) : MembersLaw (τ :: τs) := by
  intro c post d base tail b h t fence buf use g pre vars smallAll stable grows readsBase readsTail eval bad
    oom cont
  obtain ⟨small, smallRest⟩ := Values.small_cons.mp smallAll
  simp only [members]
  refine ih d base (plus base h) tail b h t fence buf _ g pre vars small stable grows readsBase
    (Reads.plus readsBase h) readsTail (fun s m hp => ?_)
    (fun ex no => bad ex fun ⟨(x, _), lay, _⟩ => no ⟨x, lay⟩) oom ?_
  · obtain ⟨size, ready, atB, atT, heads, ends, heap⟩ := eval s m hp
    rw [headSize_cons] at heads
    exact ⟨size, ready, atB, by rw [eval_plus, atB, ← BitVec.ofNat_add], atT, by omega, ends, heap⟩
  intro ws t' g₁ le₁ readsWs readsT
  by_cases found : ∃ x, Payload.Lays d b τ x h t
  case neg =>
    refine (rest d base t' b (h + 32 * τ.headSize) 0 fence buf _ g₁ (fun _ _ => False)
      (Nat.le_trans vars le₁.vars) smallRest
      (fun _ _ _ _ _ no => no) (fun _ _ _ no _ => no) (readsBase.mono le₁.vars) readsT
      (fun _ _ no => no.elim) (fun ⟨_, _, no⟩ => no.elim) oom ?_).mono fun k g₂ does =>
        does.weaken fun _ _ ⟨_, x, lay, _⟩ => found ⟨x, lay⟩
    intro ws' t'' g₂ le₂ readsWs' readsT''
    exact (cont (ws ++ ws') t'' g₂ (le₁.trans le₂) (Reads.append (readsWs.mono le₂.vars) readsWs')
      readsT'').mono fun k g₃ does => does.weaken fun _ _ no => no.1.elim
  obtain ⟨x₀, lay₀⟩ := found
  let t₁ := t + 32 * tailWords τ x₀
  have same (s : Ir.Scope) (m : Ir.Machine) (hp : pre s m) (x : τ.denote)
      (lay : Payload.Lays d b τ x h t) : x = x₀ :=
    lay_unique τ small _ _ _ _ _ _ x x₀ (eval s m hp).1
      (Payload.limit_lt (eval s m hp).1) lay lay₀
  let pre' (s : Ir.Scope) (m : Ir.Machine) : Prop := pre s m ∧ Decoded buf c s.vars m fence τ x₀ ws ∧
    b + t₁ ≤ d.stop ∧ t'.eval c s.vars = BitVec.ofNat 256 t₁
  refine (rest d base t' b (h + 32 * τ.headSize) t₁ fence buf _ g₁ pre'
    (Nat.le_trans vars le₁.vars) smallRest
    (fun s m v w le ⟨hp, rep, ends, at_⟩ => ⟨stable.mono le₁.vars s m v w le hp,
      Decoded.set readsWs le w rep, ends, by rw [(Stable.eval (c := c) readsT _) s m v w le at_]⟩)
    (fun s m m' ⟨hp, rep, ends, at_⟩ grown =>
      ⟨grows s m m' hp grown, Resident.grow rep (fun i h => grown.agree i h.2.1)
          grown.le grown.high, ends, at_⟩)
    (readsBase.mono le₁.vars) readsT (fun s m ⟨hp, _, ends, at_⟩ => ?_)
    (fun ⟨s, m, hp, _⟩ no => bad ⟨s, m, hp⟩ fun ⟨(x, xs), lay, layAll⟩ => ?_) oom ?_).mono
      fun k g₂ does => does.weaken fun s m ⟨hp, x, lay, rep, ends, at_⟩ => ?_
  · obtain ⟨size, ready, atB, _, heads, _, heap⟩ := eval s m hp
    rw [headSize_cons] at heads
    exact ⟨size, ready, atB, at_, by omega, ends, heap⟩
  · obtain rfl := same s m hp x lay
    exact no ⟨xs, layAll⟩
  · intro ws' t'' g₂ le₂ readsWs' readsT''
    refine (cont (ws ++ ws') t'' g₂ (le₁.trans le₂) (Reads.append (readsWs.mono le₂.vars) readsWs')
      readsT'').mono fun k g₃ does => does.weaken
        fun s m ⟨⟨hp, rep, _, _⟩, xs, layAll, leaves, ends, at_⟩ => ?_
    have len : (ws.map (·.eval c s.vars)).length = τ.size :=
      leaves_length τ small x₀ _ rep.leaves
    refine ⟨hp, (x₀, xs), ⟨lay₀, layAll⟩, ?_, ?_, ?_⟩
    · intro M agree
      show LeavesAll M _ _ (τ :: τs) (x₀, xs) ((ws ++ ws').map (·.eval c s.vars))
      rw [List.map_append, leavesAll_append len]
      exact ⟨rep M agree, leaves M agree⟩
    · simp only [tailsAll]; omega
    · rw [at_]; simp only [tailsAll, t₁]; congr 1; omega
  · rw [same s m hp x lay] at rep ends at_
    exact ⟨hp, rep, by simp only [t₁]; omega, by simp only [t₁]; exact at_⟩

end Omegyu.Compile.Codec
