import Omegyu.Compile.Law.Codec.PutBasic
import Omegyu.Compile.Law.Codec.Laid
import Omegyu.Compile.Law.Codec.String

/-!
# Writing static values and byte strings

`putLaw_static`: a static component is its leaves, stored in the head.
`putLaw_text`: a byte string's offset is stored in the head, then its
length word and its bytes up to a whole word are copied from where memory
holds it (`Text`) to the tail, in one move.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

theorem eval_set_one {n : Nat} {e : Ir.Expr} (reads : Sim.Reads n [e]) (c : Ir.Context)
    (ρ : Ir.Vars) {v : Nat} (le : n ≤ v) (w : U256) : e.eval c (ρ.set v w) = e.eval c ρ := by
  simpa using reads.eval_set c ρ le w

theorem toNat_ofNat_lt {n : Nat} (lt : n < 2 ^ 256) : (BitVec.ofNat 256 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

/-- A static component's writer stores its leaves. -/
theorem put_static (τ : Ty) (static : τ.dynamic = false) (ws : List Ir.Expr)
    (base head tail : Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) :
    put τ ws base head tail use = (do return storeAt head ws (← use tail)) := by
  cases τ with
  | tuple τs ns =>
    simp only [Ty.dynamic] at static
    simp only [put, static, Bool.false_eq_true, ↓reduceIte]
  | vector a n p =>
    simp only [Ty.dynamic] at static
    simp only [put, static, Bool.false_eq_true, ↓reduceIte]
  | sum τs ns l =>
    simp only [Ty.dynamic] at static
    simp only [put, static, Bool.false_eq_true, ↓reduceIte]
  | bytes | string | array _ => cases static
  | uint _ | int _ | address | bool | fixed _ | wide _ => simp only [put]

/-- A static component is written as its encoding in the head. -/
theorem putLaw_static (τ : Ty) (static : τ.dynamic = false) : PutLaw τ := by
  intro c post ws base head tail x ls B h T lo use g pre small _ _ _ _ readsTail eval cont
  rw [put_static τ static]
  refine Sat.bind ((cont tail g (.refl g) readsTail).mono fun k g₂ does => Sat.pure' ?_)
  intro s m hp
  obtain ⟨_, atHead, atTail, evals, leaves, clear, low, _, above, before, fits⟩ := eval s m hp
  have words := encode_of_leaves τ static x ls leaves
  have heads : τ.headSize = τ.size := by simp [Ty.headSize, static]
  have len : ws.length = τ.size := by
    rw [← Ty.length_encode τ x static, ← words, ← evals, List.length_map]
  have tw := tailWords_static static x
  rw [heads] at before
  rw [tw] at fits
  have clear' : ∀ g, c.cells = some g → g.hi ≤ B + h := fun g found => by
    have := clear g found; omega
  rw [run_storeAt c s k ws head m (B + h) clear' (by rw [atHead, toNat_ofNat_lt (by omega)])
    (by omega)]
  refine does s _ ⟨m, hp, ?_, ?_, ?_, ?_⟩
  · refine (Wrote.storedAt m (B + h) _).mono fun i inside => .inl ?_
    rw [List.length_map, len] at inside
    rw [heads]
    exact inside
  · have := wordsAt_storedAt m.memory (B + h) (ws.map (·.eval c s.vars)) 0 τ.size
      (by rw [List.length_map, len]; omega)
    rw [Nat.mul_zero, Nat.add_zero, List.drop_zero, List.take_of_length_le
      (by rw [List.length_map, len]; exact Nat.le_refl _)] at this
    rw [heads, this, evals, words]
    simp [headOf, static]
  · rw [tw]
    simp [wordsAt, tailOf, static]
  · rw [tw, Nat.mul_zero, Nat.add_zero]
    exact atTail

/-- The words of a byte string in memory: its length word, then its bytes. -/
theorem wordsAt_text {M : Ir.Memory} {lo heap P : Nat} {v : List UInt8}
    (text : Text M lo heap P v) :
    wordsAt M P (chunks v.length + 1) = BitVec.ofNat 256 v.length :: Bytes.pack v := by
  obtain ⟨_, _, _, length, words⟩ := text
  rw [wordsAt_succ, length]
  exact congrArg _ words

/-- Writing a byte string held at `P`: its offset `T` in the head, then its
length word and bytes copied to the tail. -/
theorem putString_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop}
    (p base head tail : Ir.Expr) (v : List UInt8) (P B h T lo : Nat)
    (use : Ir.Expr → LowerM Ir.Code) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (stable : Stable g.nextVar pre) (readsTail : Sim.Reads g.nextVar [tail])
    (eval : ∀ s m, pre s m → base.eval c s.vars = BitVec.ofNat 256 B ∧
      head.eval c s.vars = BitVec.ofNat 256 (B + h) ∧ tail.eval c s.vars = BitVec.ofNat 256 T ∧
      (p.eval c s.vars).toNat = P ∧ Text m.memory lo m.heap P v ∧
      (∀ g, c.cells = some g → g.hi ≤ lo) ∧ m.heap ≤ B ∧ h + 32 ≤ T ∧
      B + T + 32 * (chunks v.length + 1) < 2 ^ 256)
    (cont : ∀ t' g₁, g.Le g₁ → Sim.Reads g₁.nextVar [t'] →
      Sat (use t') g₁ fun k g₂ => Does c k (fun s m => ∃ m₀, pre s m₀ ∧
        Wrote m₀ m (Spans B h T 1 (chunks v.length + 1)) ∧
        wordsAt m.memory (B + h) 1 = [BitVec.ofNat 256 T] ∧
        wordsAt m.memory (B + T) (chunks v.length + 1) =
          BitVec.ofNat 256 v.length :: Bytes.pack v ∧
        t'.eval c s.vars = BitVec.ofNat 256 (T + 32 * (chunks v.length + 1))) (post g₂)) :
    Sat (putString [p] base head tail use) g fun code g' => Does c code pre (post g') := by
  let N := 32 * (chunks v.length + 1)
  let stored (m₀ : Ir.Machine) : Ir.Machine :=
    { m₀ with memory := m₀.memory.storeWord (B + h) (BitVec.ofNat 256 T) }
  let pre₁ (s : Ir.Scope) (m : Ir.Machine) : Prop :=
    (∃ m₀, pre s m₀ ∧ m = stored m₀) ∧
      (Ir.Expr.var g.nextVar).eval c s.vars = m.memory.loadWord P
  -- What holds of the machine after the head is stored.
  have facts : ∀ s m, pre₁ s m → ∃ m₀, pre s m₀ ∧ m = stored m₀ ∧
      Text m₀.memory lo m₀.heap P v ∧ m.memory.loadWord P = BitVec.ofNat 256 v.length := by
    rintro s m ⟨⟨m₀, hp, rfl⟩, _⟩
    obtain ⟨_, _, _, _, text, _, above, _, _⟩ := eval s m₀ hp
    refine ⟨m₀, hp, rfl, text, ?_⟩
    obtain ⟨_, top, _, length, _⟩ := text
    rw [← length]
    exact loadWord_storeWord_apart _ _ (.inl (by omega))
  simp only [putString, oneWord, pure_bind]
  refine Sat.bind (Sat.freshVar' ?_)
  have le₁ : g.Le { g with nextVar := g.nextVar + 1 } :=
    ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  have stable₁ : Stable (g.nextVar + 1) pre₁ := by
    rintro s m u w lu ⟨⟨m₀, hp, same⟩, var⟩
    refine ⟨⟨m₀, stable s m₀ u w (by omega) hp, same⟩, ?_⟩
    rw [eval_set_one (Reads.var (Nat.lt_succ_self g.nextVar)) c s.vars lu w]
    exact var
  refine Sat.bind (Sat.mono (Q := fun code g' => Does c code pre₁ (post g'))
    (fun copied g' does => Sat.pure' ?_) ?_)
  rotate_left
  · refine named_does stable₁ (Reads.span (Reads.var (Nat.lt_succ_self _)))
      fun size g₂ le₂ readsSize => ?_
    let pre₂ (s : Ir.Scope) (m : Ir.Machine) : Prop :=
      pre₁ s m ∧ size.eval c s.vars = (span (.var g.nextVar)).eval c s.vars
    let pre₃ (s : Ir.Scope) (m : Ir.Machine) : Prop :=
      ∃ m₁, pre₂ s m₁ ∧ m = { m₁ with memory := m₁.memory.write (B + T) (m₁.memory.read P N) }
    have below : g.nextVar + 1 ≤ g₂.nextVar := le₂.vars
    have readsSpan : Sim.Reads g₂.nextVar [span (.var g.nextVar)] :=
      Reads.span (Reads.var (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) below))
    have stable₃ : Stable g₂.nextVar pre₃ := by
      rintro s m u w lu ⟨m₁, ⟨h₁, same⟩, rfl⟩
      refine ⟨m₁, ⟨stable₁ s m₁ u w (Nat.le_trans below lu) h₁, ?_⟩, rfl⟩
      rw [eval_set_one readsSize c s.vars lu w, eval_set_one readsSpan c s.vars lu w]
      exact same
    -- What holds where the copy is made.
    have sized : ∀ s m, pre₂ s m → ∃ m₀, pre s m₀ ∧ m = stored m₀ ∧
        Text m₀.memory lo m₀.heap P v ∧ size.eval c s.vars = BitVec.ofNat 256 N := by
      intro s m ⟨h₁, same⟩
      obtain ⟨m₀, hp, rfl, text, length⟩ := facts s _ h₁
      refine ⟨m₀, hp, rfl, text, ?_⟩
      obtain ⟨_, top, high, _, _⟩ := text
      rw [same, span_eval c s.vars _ v.length (by rw [h₁.2, length]) (by omega)]
      rfl
    refine Sat.bind (Sat.mono (Q := fun code g' => Does c code pre₃ (post g'))
      (fun rest g' does => Sat.pure' ?_) ?_)
    rotate_left
    · refine named_does stable₃
        (Reads.sum (readsTail.mono (Nat.le_trans (Nat.le_succ _) below)) readsSize)
        fun t' g₃ le₃ readsT => ?_
      refine (cont t' g₃ ((le₁.trans le₂).trans le₃) readsT).mono fun k g₄ does =>
        does.weaken fun s m ⟨h₃, at_⟩ => ?_
      obtain ⟨m₁, h₂, rfl⟩ := h₃
      obtain ⟨m₀, hp, rfl, text, sizeEval⟩ := sized s m₁ h₂
      obtain ⟨_, _, atTail, _, _, _, above, before, fits⟩ := eval s m₀ hp
      have ⟨_, top, _, _, _⟩ := text
      have copied := Wrote.write (stored m₀) (B + T) ((stored m₀).memory.read P N)
      rw [Ir.Memory.size_read] at copied
      refine ⟨m₀, hp, (Wrote.storeWord m₀ (B + h) _).trans copied
        (fun i r => .inl (by unfold Within at r ⊢; omega))
        (fun i r => .inr (by unfold Within at r ⊢; omega)), ?_, ?_, ?_⟩
      · rw [wordsAt_wrote copied fun i lo hi r => by unfold Within at r; omega]
        exact wordsAt_storeWord _ _ _
      · rw [wordsAt_copy _ _ _ _ _ (Nat.le_refl _),
          wordsAt_wrote (Wrote.storeWord m₀ (B + h) _) fun i lo hi r => by
            unfold Within at r; unfold chunks at hi; omega]
        exact wordsAt_text text
      · rw [at_, eval_sum, atTail, sizeEval, ← BitVec.ofNat_add]
    · refine does_mcopy (B + T) P N (fun s m h₂ => ?_) does
      obtain ⟨m₀, hp, rfl, text, sizeEval⟩ := sized s m h₂
      obtain ⟨atBase, _, atTail, atP, _, clear, above, _, fits⟩ := eval s m₀ hp
      obtain ⟨low, top, _, _, _⟩ := text
      refine ⟨?_, atP, by rw [sizeEval, toNat_ofNat_lt (by omega)], fun cells found => ?_,
        fun cells found => ?_⟩
      · rw [eval_sum, atBase, atTail, ← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]
      · have := clear cells found; omega
      · have := clear cells found; omega
  · -- The head, then the length word.
    refine does_mstore (B + h) (BitVec.ofNat 256 T) (fun s m hp => ?_)
      (does_mload g.nextVar P (Nat.le_refl _) (fun s m u w lu ⟨m₀, hp, same⟩ =>
        ⟨m₀, stable s m₀ u w lu hp, same⟩) (fun s m ⟨m₀, hp, _⟩ => ?_) does)
    · obtain ⟨_, atHead, atTail, _, text, clear, above, before, fits⟩ := eval s m hp
      obtain ⟨_, top, _, _, _⟩ := text
      refine ⟨by rw [atHead, toNat_ofNat_lt (by omega)], atTail, fun cells found => ?_⟩
      have := clear cells found; omega
    · obtain ⟨_, _, _, atP, text, clear, _, _, _⟩ := eval s m₀ hp
      obtain ⟨low, _, _, _, _⟩ := text
      exact ⟨atP, fun cells found => Nat.le_trans (clear cells found) low⟩

/-- A byte string is written as its offset in the head and its encoding,
copied from where memory holds it, in the tail. -/
theorem putLaw_text {τ : Ty} (text : τ = .bytes ∨ τ = .string) : PutLaw τ := by
  rcases text with rfl | rfl
  all_goals
    intro c post ws base head tail x ls B h T lo use g pre _ stable _ _ _ readsTail eval cont
    have tw : tailWords _ x = chunks x.length + 1 := by
      simp [tailWords, Ty.dynamic, Ty.abi, encode_bytes, encode_string, Bytes.length_pack,
        chunks]
    match ws with
    | [] => exact Sat.bind Sat.throw'
    | _ :: _ :: _ => exact Sat.bind Sat.throw'
    | [p] =>
      refine putString_does p base head tail x (ls.headD 0).toNat B h T lo use g pre stable
        readsTail (fun s m hp => ?_) fun t' g₁ le₁ readsT => (cont t' g₁ le₁ readsT).mono
          fun k g₂ does => does.weaken fun s m ⟨m₀, hp, wrote, first, rest, at_⟩ => ?_
      · obtain ⟨atBase, atHead, atTail, evals, leaves, clear, _, _, above, before, fits⟩ :=
          eval s m hp
        obtain ⟨P, rfl, text⟩ := leaves
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at evals
        rw [tw] at fits
        exact ⟨atBase, atHead, atTail, by rw [evals]; rfl, text, clear, above,
          by simpa [Ty.headSize, Ty.dynamic] using before, fits⟩
      · refine ⟨m₀, hp, ?_, ?_, ?_, ?_⟩
        · simpa [Ty.headSize, Ty.dynamic, tw] using wrote
        · simpa [Ty.headSize, Ty.dynamic, headOf] using first
        · simpa [tw, tailOf, Ty.dynamic, Ty.abi, encode_string, encode_bytes] using rest
        · rw [tw]; exact at_

end Omegyu.Compile.Codec
