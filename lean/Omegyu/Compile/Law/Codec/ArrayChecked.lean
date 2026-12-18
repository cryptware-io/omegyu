import Omegyu.Compile.Law.Codec.ArrayFacts

/-!
# Checking the values of an array of static values in memory

`checked_does`: the code `checked a p count rest` makes goes on with `rest`
when the words of each of the `n` values of the array at `P` in memory
encode a value of `a`, and reverts without data otherwise.  It reads and
checks each value in a loop (`repeated_does`), or makes no check when
every word encodes a value (`encodes_of_unchecked`).
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- Words pass the checks of leaves whose types `invalid` checks none of. -/
theorem leavesOk_of_none : (types : List Ty) →
    types.all (fun τ => (invalid τ (lit 0)).isNone) = true → (ws : List U256) →
    leavesOk types ws = true
  | [], _, _ => rfl
  | _ :: _, _, [] => rfl
  | τ :: types, unchecked, w :: ws => by
    simp only [List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at unchecked
    simp only [leavesOk, leafOk_of_none τ (lit 0) w unchecked.1, Bool.true_and]
    exact leavesOk_of_none types (by simpa using unchecked.2) ws

/-- When the codec checks nothing of an array's values, every word encodes
a value. -/
theorem encodes_of_unchecked {a : Ty} (static : a.dynamic = false) (small : a.small = true)
    (unchecked : ((leaves a).all (fun τ => (invalid τ (lit 0)).isNone) && !hasSum a) = true)
    (ws : List U256) (len : ws.length = a.size) : ∃ x, ws = a.encode x := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at unchecked
  refine (valid a static small ws len).mp ?_
  rw [leavesOk_of_none _ unchecked.1, canonOk_noSum a unchecked.2]
  rfl

/-- Words that pass the checks of a static type's leaves and sums encode a
value of it. -/
theorem encodes_of_checks {a : Ty} (static : a.dynamic = false) (small : a.small = true)
    {ws : List U256} (len : ws.length = a.size) :
    (leavesOk (leaves a) ws = true ∧ canonOk a ws = true) ↔ ∃ x, ws = a.encode x := by
  rw [← valid a static small ws len, Bool.and_eq_true]

/-- A turn of the loop `checked` makes: it reads the words of the value
`i` of the array at `P` and goes on to the next turn when they encode a
value of `a`, and reverts without data otherwise. -/
theorem checkTurn_does {c : Ir.Context} (a : Ty) (static : a.dynamic = false)
    (small : a.small = true) (p : Ir.Expr) (P n idx : Nat)
    (Inv : Nat → List U256 → Ir.Scope → Ir.Machine → Prop) (Q : Ir.Outcome → Prop)
    (g₁ : Lowering) (lt : idx < g₁.nextVar) (readsP : Sim.Reads idx [p])
    (eval : ∀ i vals s₀ m, Inv i vals s₀ m → p.eval c s₀.vars = BitVec.ofNat 256 P ∧
      n < 2 ^ 64 ∧ P + 32 + 32 * a.size * n < 2 ^ 64 ∧
      ∀ cells, c.cells = some cells → cells.hi ≤ P)
    (bad : ∀ i s₀ m, i < n → Inv i [] s₀ m →
      (¬ ∃ x, wordsAt m.memory (P + 32 + 32 * a.size * i) a.size = a.encode x) →
      Q (.reverted .empty))
    (next : ∀ i s₀ m, i < n → Inv i [] s₀ m →
      (∃ x, wordsAt m.memory (P + 32 + 32 * a.size * i) a.size = a.encode x) →
      Inv (i + 1) [] s₀ m) :
    Sat (named (itemAt p (.var idx) (leaves a).length) fun item =>
      loadAt item (leaves a).length fun ws => do
        return validated (leaves a) ws (← canonical a ws (pure (.continue_ []))))
      g₁ fun body _ => Does c body (Turn idx [] n Inv Q) Q := by
  have len := length_leaves a small
  have sizeLe := size_le_of_small a small
  refine named_does (post := fun _ => Q) (Turn.stable lt (by simp))
    (Reads.itemAt (readsP.mono (Nat.le_of_lt lt)) (Reads.var lt) _)
    fun item g₂ le₂ readsItem => ?_
  -- Where the value is.
  have where_ (s : Ir.Scope) (m : Ir.Machine) (h : Turn idx [] n Inv Q s m ∧
      item.eval c s.vars = (itemAt p (.var idx) (leaves a).length).eval c s.vars) :
      ∃ s₀ i, i < n ∧ Inv i [] s₀ m ∧
        (∀ vals' m', Inv (i + 1) vals' s₀ m' → Q (s.next vals' m')) ∧
        item.eval c s.vars = BitVec.ofNat 256 (P + 32 + 32 * a.size * i) ∧
        P + 32 + 32 * a.size * i + 32 * a.size < 2 ^ 64 ∧
        ∀ cells, c.cells = some cells → cells.hi ≤ P := by
    obtain ⟨⟨s₀, i, vals, bound, inv, _, same, at_, vars, after⟩, hitem⟩ := h
    simp only [List.map_nil] at vars
    subst vars
    obtain ⟨hp, nLt, fits, clear⟩ := eval i [] s₀ m inv
    have hp' : p.eval c s.vars = BitVec.ofNat 256 P := by
      rw [← hp]
      exact Ir.Expr.eval_congr c p fun v free =>
        same v (Nat.lt_of_lt_of_le (readsP p List.mem_cons_self v free) (Nat.le_refl _))
    have within : 32 * a.size * (i + 1) ≤ 32 * a.size * n := Nat.mul_le_mul_left _ bound
    rw [Nat.mul_succ] at within
    refine ⟨s₀, i, bound, inv, after, ?_, by omega, clear⟩
    rw [hitem, len, itemAt_eval c s.vars p (.var idx) a.size P i hp' at_ (by omega) (by omega)
      (by omega)]
  -- The words read, checked.
  refine loadAt_sat _ item fun g₃ le₃ next₃ => ?_
  let vs := List.range' g₂.nextVar (leaves a).length
  let Found (ws : List U256) (s' : Ir.Scope) (m : Ir.Machine) : Prop :=
    (∃ s₀ i, i < n ∧ Inv i [] s₀ m ∧ ws = wordsAt m.memory (P + 32 + 32 * a.size * i) a.size ∧
      ∀ m', Inv (i + 1) [] s₀ m' → Q (s'.next [] m')) ∧
    (vs.map Ir.Expr.var).map (·.eval c s'.vars) = ws ∧ leavesOk (leaves a) ws = true
  refine Sat.bind ((Sat.forall (ι := List U256) [] fun ws =>
    canonical_does (post := fun _ => Q) a static small (vs.map Ir.Expr.var) ws _ g₃ (Found ws)
      (fun s m h => h.2.1) ?_ ?_).mono fun k g₄ each => Sat.pure' ?_)
  · rintro ⟨s', m, ⟨s₀, i, bound, inv, rfl, _⟩, _, ok⟩ no g'
    refine bad i s₀ m bound inv fun found => ?_
    have := (encodes_of_checks static small (by simp [wordsAt])).mpr found
    rw [no] at this
    exact Bool.false_ne_true this.2
  · refine Sat.pure' fun s' m h => ?_
    obtain ⟨⟨⟨s₀, i, bound, inv, same, after⟩, _, ok⟩, canon⟩ := h
    subst same
    simp only [Ir.Code.run, List.map_nil]
    exact after m (next i s₀ m bound inv
      ((encodes_of_checks static small (by simp [wordsAt])).mp ⟨ok, canon⟩))
  intro s m h
  obtain ⟨s₀, i, bound, inv, after, hitem, fits, clear⟩ := where_ s m h
  have above : ∀ v ∈ vs, g₂.nextVar ≤ v := fun v mem => (List.mem_range'_1.mp mem).1
  rw [run_loadsAt c _ vs item s m (P + 32 + 32 * a.size * i) (fun cells found => by
      have := clear cells found; omega) readsItem above
      (by rw [hitem, toNat_lit (by omega)]) (by simp only [vs, List.length_range']; omega),
    run_validated]
  have bound' : (vs.map Ir.Expr.var).map (·.eval c (s.vars.bind vs
      (wordsAt m.memory (P + 32 + 32 * a.size * i) vs.length))) =
      wordsAt m.memory (P + 32 + 32 * a.size * i) a.size := by
    rw [List.map_map]
    show vs.map (s.vars.bind vs _) = _
    rw [map_bound vs List.nodup_range' (by simp [wordsAt]), List.length_range', len]
  rw [bound']
  split
  · next ok =>
    exact each _ _ m ⟨⟨s₀, i, bound, inv, rfl, fun m' inv' => after [] m' inv'⟩, bound', ok⟩
  · next no =>
    refine bad i s₀ m bound inv fun found => ?_
    have := (encodes_of_checks static small (by simp [wordsAt])).mpr found
    exact no this.1

/-- Each of the `n` values of an array of static values at `P` in memory
encodes a value of `a`. -/
def Encoded (M : Ir.Memory) (a : Ty) (P n : Nat) : Prop :=
  ∀ i < n, ∃ x, wordsAt M (P + 32 + 32 * a.size * i) a.size = a.encode x

/-- Checking an array of `n` static values at `P` in memory: the code goes on
with `rest` when each encodes a value of `a`, and reverts without data
otherwise. -/
theorem checked_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} (a : Ty)
    (static : a.dynamic = false) (small : a.small = true) (p count : Ir.Expr)
    (rest : LowerM Ir.Code) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop) (P n : Nat)
    (readsP : Sim.Reads g.nextVar [p])
    (eval : ∀ s m, pre s m → p.eval c s.vars = BitVec.ofNat 256 P ∧
      count.eval c s.vars = BitVec.ofNat 256 n ∧ n < 2 ^ 64 ∧
      P + 32 + 32 * a.size * n < 2 ^ 64 ∧ ∀ cells, c.cells = some cells → cells.hi ≤ P)
    (bad : (∃ s m, pre s m ∧ ¬ Encoded m.memory a P n) → ∀ g', post g' (.reverted .empty))
    (cont : ∀ g₁, g.Le g₁ → Sat rest g₁ fun k g₂ =>
      Does c k (fun s m => pre s m ∧ Encoded m.memory a P n) (post g₂)) :
    Sat (checked a p count rest) g fun code g' => Does c code pre (post g') := by
  unfold checked
  simp only []
  split
  · next unchecked =>
    refine (cont g (.refl g)).mono fun k g' does s m h => does s m ⟨h, fun i _ => ?_⟩
    exact encodes_of_unchecked static small unchecked _ (by simp [wordsAt])
  · let Inv (i : Nat) (vals : List U256) (s₀ : Ir.Scope) (m : Ir.Machine) : Prop :=
      vals = [] ∧ pre s₀ m ∧ Encoded m.memory a P i
    refine repeated_does count [] _ (fun _ => rest) g pre n Inv (fun _ _ _ _ h => by
      rw [h.1]; rfl)
      (fun s m h => ⟨(eval s m h).2.1, by have := (eval s m h).2.2.1; omega, rfl, h,
        fun i lt => by omega⟩)
      (fun g₁ le₁ next₁ => ?_) (fun g₂ le₂ _ => ?_)
    · refine (Sat.forall (ι := Lowering) g fun g' => checkTurn_does (Q := post g') a static
        small p P n g.nextVar Inv g₁ (by rw [next₁]; omega) readsP
        (fun i vals s₀ m inv => ⟨(eval s₀ m inv.2.1).1, (eval s₀ m inv.2.1).2.2⟩)
        (fun i s₀ m lt inv no => bad ⟨s₀, m, inv.2.1, fun all => no (all i lt)⟩ g')
        (fun i s₀ m lt inv found => ⟨rfl, inv.2.1, fun j lt' => ?_⟩)).mono
        fun body g₂ each g' _ => each g'
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with lt'' | same
      · exact inv.2.2 j lt''
      · rw [same]; exact found
    · refine (cont g₂ le₂).mono fun k g₃ does s m h => ?_
      obtain ⟨s₀, vals, same, inv⟩ := h
      rw [inv.1] at same
      subst same
      exact does _ m ⟨inv.2.1, inv.2.2⟩

end Omegyu.Compile.Codec
