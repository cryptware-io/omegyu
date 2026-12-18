import Omegyu.Compile.Law.Codec.SumZero
import Omegyu.Compile.Law.Codec.Load

/-!
# The check of a dynamic sum's alternatives

`ownCheck_dyn`: `ownCheck tag τs es rest` reverts without data unless the
tag is at most the last index and every alternative but the one it names
is at its zero (`altsZero`), the length of each byte string and array among
the leaves read from memory (`nonzero_does`); it goes on with `rest`
otherwise.  `altsZero_iff` and `spread_iff`: for leaves in memory of values
that fit, that holds exactly when the values are what a sum of that index
spreads to.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- A leaf that is an address in memory is outside the cells the context
guards. -/
def ptrClear (c : Ir.Context) (σ : Ty) (w : U256) : Prop :=
  isPtr σ = true → ∀ g, c.cells = some g → g.hi ≤ w.toNat

/-- What `nonzero` gives of leaves: none when they are at their zeros, an
expression that is zero exactly when they are. -/
def Zeroed (c : Ir.Context) (ρ : Ir.Vars) (M : Ir.Memory) (ls : List Ty) (ws : List U256) :
    Option Ir.Expr → Prop
  | none => Leafwise (leafZero M) ls ws
  | some x => (x.eval c ρ = 0 ↔ Leafwise (leafZero M) ls ws)

/-- `nonzero` of leaves `ls` with words `es`: what it gives is zero exactly
when the leaves are at their zeros. -/
theorem nonzero_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} :
    (ls : List Ty) → (es : List Ir.Expr) → (use : Option Ir.Expr → LowerM Ir.Code) →
    (g : Lowering) → (pre : Ir.Scope → Ir.Machine → Prop) → Stable g.nextVar pre →
    Sim.Reads g.nextVar es →
    (∀ s m, pre s m → Leafwise (ptrClear c) ls (es.map (·.eval c s.vars))) →
    (∀ o g₁, g.Le g₁ → (∀ x, o = some x → Sim.Reads g₁.nextVar [x]) →
      Sat (use o) g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
        Zeroed c s.vars m.memory ls (es.map (·.eval c s.vars)) o) (post g₂)) →
    Sat (nonzero ls es use) g fun code g' => Does c code pre (post g')
  | [], es, use, g, pre, _, _, _, cont => by
    simp only [nonzero]
    exact (cont none g (.refl g) (fun _ h => by cases h)).mono fun k _ d =>
      d.weaken fun s m h => ⟨h, trivial⟩
  | _ :: _, [], use, g, pre, _, _, _, cont => by
    simp only [nonzero]
    exact (cont none g (.refl g) (fun _ h => by cases h)).mono fun k _ d =>
      d.weaken fun s m h => ⟨h, trivial⟩
  | τ :: τs, e :: es, use, g, pre, stable, reads, clear, cont => by
    have readsE : Sim.Reads g.nextVar [e] := (Reads.cons.mp reads).1
    have readsEs : Sim.Reads g.nextVar es := (Reads.cons.mp reads).2
    have step : ∀ (x : Ir.Expr) (g₀ : Lowering) (pre₀ : Ir.Scope → Ir.Machine → Prop),
        g.Le g₀ → Stable g₀.nextVar pre₀ → Sim.Reads g₀.nextVar [x] →
        (∀ s m, pre₀ s m → pre s m ∧
          (x.eval c s.vars = 0 ↔ leafZero m.memory τ (e.eval c s.vars))) →
        Sat (nonzero τs es fun rest =>
          use (some (match rest with | some r => .bin .or x r | none => x))) g₀
          fun code g' => Does c code pre₀ (post g') := by
      intro x g₀ pre₀ le₀ stable₀ readsX hold
      refine nonzero_does τs es _ g₀ pre₀ stable₀ (readsEs.mono le₀.vars)
        (fun s m h => (clear s m (hold s m h).1).2) fun o g₁ le₁ readsO => ?_
      refine (cont _ g₁ (le₀.trans le₁) ?_).mono fun k g₂ d =>
        d.weaken fun s m ⟨h, z⟩ => ⟨(hold s m h).1, ?_⟩
      · intro y hy
        cases o with
        | none =>
          simp only [Option.some.injEq] at hy
          subst hy
          exact readsX.mono le₁.vars
        | some r =>
          simp only [Option.some.injEq] at hy
          subst hy
          exact Reads.bin.mpr ⟨readsX.mono le₁.vars, readsO r rfl⟩
      · show _ = 0 ↔ leafZero m.memory τ (e.eval c s.vars) ∧ _
        rw [← (hold s m h).2]
        cases o with
        | none =>
          simp only [Zeroed] at z
          simp only [z, and_true]
        | some r =>
          simp only [Zeroed] at z
          show x.eval c s.vars ||| r.eval c s.vars = 0 ↔ _
          rw [Wide.or_eq_zero, z]
    have word (word : isPtr τ = false) :
        Sat (nonzero τs es fun rest =>
          use (some (match rest with | some r => .bin .or e r | none => e))) g
          fun code g' => Does c code pre (post g') :=
      step e g pre (.refl g) stable readsE fun s m h => ⟨h, by simp [leafZero, word]⟩
    have ptr (ptr : isPtr τ = true) :
        Sat (do
          let length ← freshVar
          return .mload length e (← nonzero τs es fun rest =>
            use (some (match rest with
              | some r => .bin .or (.var length) r
              | none => .var length))))
          g fun code g' => Does c code pre (post g') := by
      refine Sat.bind (Sat.freshVar' ?_)
      have le : g.Le { g with nextVar := g.nextVar + 1 } :=
        ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩
      have readsV : Sim.Reads (g.nextVar + 1) [.var g.nextVar] := Reads.var (Nat.lt_succ_self _)
      refine Sat.bind ((step (.var g.nextVar) _ (fun s m => pre s m ∧
        (Ir.Expr.var g.nextVar).eval c s.vars = m.memory.loadWord (e.eval c s.vars).toNat) le
        ((stable.mono le.vars).and (stable_loaded readsV (readsE.mono le.vars))) readsV
        fun s m h => ⟨h.1, ?_⟩).mono fun k g' d => Sat.pure' ?_)
      · simp only [leafZero, ptr, ↓reduceIte, h.2]
      · exact does_mload_at g.nextVar (Nat.le_refl _) stable readsE
          (fun s m h => (clear s m h).1 ptr) d
    cases τ with
    | bytes => exact ptr rfl
    | string => exact ptr rfl
    | array a => exact ptr rfl
    | uint n => exact word rfl
    | int n => exact word rfl
    | address => exact word rfl
    | bool => exact word rfl
    | fixed n => exact word rfl
    | wide k => exact word rfl
    | tuple τs' ns => exact word rfl
    | vector a n p => exact word rfl
    | sum τs' ns l => exact word rfl

/-- Each alternative from the `j`th on is the one the tag `T` names or at
its zero, its leaves `ws`. -/
def altsZero (M : Ir.Memory) (T : Nat) : Nat → List Ty → List U256 → Prop
  | _, [], _ => True
  | j, τ :: τs, ws => (T = j ∨ Leafwise (leafZero M) (leaves τ) (ws.take τ.size)) ∧
      altsZero M T (j + 1) τs (ws.drop τ.size)

/-- `ownCheck`'s check of the alternatives from the `j`th on. -/
theorem alternatives_dyn {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} {tag : Ir.Expr}
    {rest : LowerM Ir.Code} :
    (j : Nat) → (τs : List Ty) → (es : List Ir.Expr) → (g : Lowering) →
    (pre : Ir.Scope → Ir.Machine → Prop) →
    Values.small τs = true → j + τs.length ≤ 2 ^ 256 → Stable g.nextVar pre →
    Sim.Reads g.nextVar [tag] → Sim.Reads g.nextVar es →
    (∀ s m, pre s m → Leafwise (ptrClear c) (leavesAll τs) (es.map (·.eval c s.vars))) →
    ((∃ s m, pre s m ∧ ¬ altsZero m.memory (tag.eval c s.vars).toNat j τs
      (es.map (·.eval c s.vars))) → ∀ g', post g' (.reverted .empty)) →
    (∀ g₁, g.Le g₁ → Sat rest g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
      altsZero m.memory (tag.eval c s.vars).toNat j τs (es.map (·.eval c s.vars))) (post g₂)) →
    Sat (ownCheck.alternatives tag rest j τs es) g fun code g' => Does c code pre (post g')
  | _, [], _, g, _, _, _, _, _, _, _, _, cont => by
    simp only [ownCheck.alternatives]
    exact (cont g (.refl g)).mono fun k _ d => d.weaken fun s m h => ⟨h, trivial⟩
  | j, τ :: τs, es, g, pre, small, bound, stable, readsTag, readsEs, clear, bad, cont => by
    rw [Values.small_cons] at small
    have lenL := length_leaves τ small.1
    have jlt : j < 2 ^ 256 := by simp at bound; omega
    have readsTake : Sim.Reads g.nextVar (es.take τ.size) :=
      fun w m => readsEs w (List.mem_of_mem_take m)
    have readsDrop : Sim.Reads g.nextVar (es.drop τ.size) :=
      fun w m => readsEs w (List.mem_of_mem_drop m)
    have split (s : Ir.Scope) (m : Ir.Machine) (h : pre s m) :
        Leafwise (ptrClear c) (leaves τ) ((es.take τ.size).map (·.eval c s.vars)) ∧
          Leafwise (ptrClear c) (leavesAll τs) ((es.drop τ.size).map (·.eval c s.vars)) := by
      have all := clear s m h
      simp only [leavesAll] at all
      rw [leafwise_append, lenL, ← List.map_take, ← List.map_drop] at all
      exact all
    let Z (s : Ir.Scope) (m : Ir.Machine) : Prop :=
      Leafwise (leafZero m.memory) (leaves τ) ((es.take τ.size).map (·.eval c s.vars))
    have unfoldZ (s : Ir.Scope) (m : Ir.Machine) :
        altsZero m.memory (tag.eval c s.vars).toNat j (τ :: τs) (es.map (·.eval c s.vars)) ↔
          ((tag.eval c s.vars).toNat = j ∨ Z s m) ∧ altsZero m.memory (tag.eval c s.vars).toNat
            (j + 1) τs ((es.drop τ.size).map (·.eval c s.vars)) := by
      simp only [altsZero, Z, List.map_take, List.map_drop]
    have stableZ (g₁ : Lowering) (le : g.Le g₁) :
        Stable g₁.nextVar fun s m => (tag.eval c s.vars).toNat = j ∨ Z s m := by
      intro s m v w hv h
      have ht := (Stable.eval (readsTag.mono le.vars) (tag.eval c s.vars)) s m v w hv rfl
      have hz := (Stable.evals (c := c) (readsTake.mono le.vars)
        ((es.take τ.size).map (·.eval c s.vars))) s m v w hv rfl
      simp only at ht hz
      show (tag.eval c (s.vars.set v w)).toNat = j ∨ Leafwise (leafZero m.memory) (leaves τ)
        ((es.take τ.size).map (·.eval c (s.vars.set v w)))
      rw [ht, hz]
      exact h
    have next (g₁ : Lowering) (le₁ : g.Le g₁) (pre₁ : Ir.Scope → Ir.Machine → Prop)
        (stable₁ : Stable g₁.nextVar pre₁)
        (imp : ∀ s m, pre₁ s m → pre s m ∧ ((tag.eval c s.vars).toNat = j ∨ Z s m)) :
        Sat (ownCheck.alternatives tag rest (j + 1) τs (es.drop τ.size)) g₁
          fun code g' => Does c code pre₁ (post g') :=
      alternatives_dyn (j + 1) τs (es.drop τ.size) g₁ pre₁ small.2 (by simp at bound; omega)
        stable₁ (readsTag.mono le₁.vars) (readsDrop.mono le₁.vars)
        (fun s m h => (split s m (imp s m h).1).2)
        (fun ⟨s, m, h, no⟩ => bad ⟨s, m, (imp s m h).1, fun all =>
          no ((unfoldZ s m).mp all).2⟩)
        fun g₂ le₂ => (cont g₂ (le₁.trans le₂)).mono fun k _ d =>
          d.weaken fun s m ⟨h, all⟩ => ⟨(imp s m h).1, (unfoldZ s m).mpr ⟨(imp s m h).2, all⟩⟩
    simp only [ownCheck.alternatives]
    refine nonzero_does (leaves τ) (es.take τ.size) _ g pre stable readsTake
      (fun s m h => (split s m h).1) fun o g₁ le₁ readsO => ?_
    cases o with
    | none =>
      exact (next g₁ le₁ (fun s m => pre s m ∧ ((tag.eval c s.vars).toNat = j ∨ Z s m))
        ((stable.mono le₁.vars).and (stableZ g₁ le₁)) fun s m h => h).mono fun k _ d =>
          d.weaken fun s m h => ⟨h.1, .inr h.2⟩
    | some x =>
      refine Sat.bind ((next g₁ le₁
        (fun s m => pre s m ∧ ((tag.eval c s.vars).toNat = j ∨ Z s m))
        ((stable.mono le₁.vars).and (stableZ g₁ le₁)) fun s m h => h).mono
          fun k g' d => Sat.pure' ?_)
      refine does_check (fun ⟨s, m, ⟨h, z⟩, cond⟩ => bad ⟨s, m, h, fun all => ?_⟩ g')
        (d.weaken fun s m ⟨⟨h, z⟩, cond⟩ => ⟨h, ?_⟩)
      · rw [held_eval c _ _ _ _ jlt] at cond
        rcases ((unfoldZ s m).mp all).1 with tj | zj
        · exact cond.1 tj
        · exact cond.2 (z.mpr zj)
      · have no : ¬ (_ ≠ (0 : U256)) := fun ne => ne cond
        rw [held_eval c _ _ _ _ jlt] at no
        by_cases tj : (tag.eval c s.vars).toNat = j
        · exact .inl tj
        · exact .inr (z.mp (Decidable.of_not_not fun nz => no ⟨tj, nz⟩))

/-- `ownCheck` of a dynamic sum: the tag at most the last index and each
other alternative at its zero. -/
theorem ownCheck_dyn {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} {tag : Ir.Expr}
    {τs : List Ty} {es : List Ir.Expr} {rest : LowerM Ir.Code} {g : Lowering}
    {pre : Ir.Scope → Ir.Machine → Prop}
    (small : Values.small τs = true) (count : τs.length < 2 ^ 256)
    (stable : Stable g.nextVar pre) (readsTag : Sim.Reads g.nextVar [tag])
    (readsEs : Sim.Reads g.nextVar es)
    (clear : ∀ s m, pre s m → Leafwise (ptrClear c) (leavesAll τs) (es.map (·.eval c s.vars)))
    (bad : (∃ s m, pre s m ∧ ¬ ((tag.eval c s.vars).toNat ≤ τs.length - 1 ∧
      altsZero m.memory (tag.eval c s.vars).toNat 0 τs (es.map (·.eval c s.vars)))) →
      ∀ g', post g' (.reverted .empty))
    (cont : ∀ g₁, g.Le g₁ → Sat rest g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
      (tag.eval c s.vars).toNat ≤ τs.length - 1 ∧
      altsZero m.memory (tag.eval c s.vars).toNat 0 τs (es.map (·.eval c s.vars))) (post g₂)) :
    Sat (ownCheck tag τs es rest) g fun code g' => Does c code pre (post g') := by
  have stableT : Stable g.nextVar fun s _ => (tag.eval c s.vars).toNat ≤ τs.length - 1 := by
    intro s m v w hv h
    have ht := (Stable.eval readsTag (tag.eval c s.vars)) s m v w hv rfl
    simp only at ht ⊢
    rw [ht]
    exact h
  show Sat (do
    let zeros ← ownCheck.alternatives tag rest 0 τs es
    pure (Ir.Code.branch (.bin .gt tag (lit (τs.length - 1))) revertEmpty zeros)) g _
  refine Sat.bind ((alternatives_dyn 0 τs es g
    (fun s m => pre s m ∧ (tag.eval c s.vars).toNat ≤ τs.length - 1) small (by omega)
    (stable.and stableT) readsTag readsEs (fun s m h => clear s m h.1)
    (fun ⟨s, m, h, no⟩ => bad ⟨s, m, h.1, fun ⟨_, all⟩ => no all⟩)
    fun g₁ le₁ => (cont g₁ le₁).mono fun k _ d =>
      d.weaken fun s m h => ⟨h.1.1, h.1.2, h.2⟩).mono fun k g' d => Sat.pure' ?_)
  refine does_check (fun ⟨s, m, h, cond⟩ => bad ⟨s, m, h, fun ⟨le, _⟩ => ?_⟩ g')
    (d.weaken fun s m h => ⟨h.1, ?_⟩)
  · rw [gt_lit_eval c _ _ _ (by omega)] at cond
    omega
  · have no : ¬ (_ ≠ (0 : U256)) := fun ne => ne h.2
    rw [gt_lit_eval c _ _ _ (by omega)] at no
    omega

/-- Each value from the `j`th on is the one at the index `T` or its type's
zero. -/
def othersZero (T : Nat) : Nat → (τs : List Ty) → Values τs → Prop
  | _, [], _ => True
  | j, τ :: τs, (x, xs) => (T = j ∨ x = τ.zero) ∧ othersZero T (j + 1) τs xs

/-- `altsZero` of the leaves in memory of represented values is `othersZero`
of the values. -/
theorem altsZero_iff {M : Ir.Memory} {lo heap T : Nat} : (j : Nat) → (τs : List Ty) →
    Values.small τs = true → (xs : Values τs) → (ws : List U256) →
    LeavesAll M lo heap τs xs ws →
    (altsZero M T j τs ws ↔ othersZero T j τs xs)
  | _, [], _, _, _, _ => Iff.rfl
  | j, τ :: τs, small, (x, xs), ws, ⟨first, rest⟩ => by
    rw [Values.small_cons] at small
    simp only [altsZero, othersZero]
    rw [leaves_zero τ small.1 x _ first, altsZero_iff (j + 1) τs small.2 xs _ rest]

theorem othersZero_below {T : Nat} : (j : Nat) → (τs : List Ty) → (xs : Values τs) → T < j →
    (othersZero T j τs xs ↔ xs = Values.zero τs)
  | _, [], (), _ => by simp [othersZero, Values.zero]
  | j, τ :: τs, (x, xs), lt => by
    have rest := othersZero_below (T := T) (j + 1) τs xs (by omega)
    simp only [othersZero, Values.zero, Prod.mk.injEq, rest]
    constructor
    · rintro ⟨tj | zx, rest⟩
      · omega
      · exact ⟨zx, rest⟩
    · rintro ⟨zx, rest⟩
      exact ⟨.inr zx, rest⟩

theorem othersZero_succ {T : Nat} : (j : Nat) → (τs : List Ty) → (xs : Values τs) →
    (othersZero (T + 1) (j + 1) τs xs ↔ othersZero T j τs xs)
  | _, [], () => Iff.rfl
  | j, τ :: τs, (x, xs) => by
    simp only [othersZero, othersZero_succ (j + 1) τs xs, Nat.add_right_cancel_iff]

/-- Values of each alternative are what a sum of index `T` spreads to
exactly when `T` is at most the last index and the others are zeros. -/
theorem spread_iff : (τs : List Ty) → τs ≠ [] → (T : Nat) → (xs : Values τs) →
    (T ≤ τs.length - 1 ∧ othersZero T 0 τs xs ↔
      ∃ v, Choice.index τs v = T ∧ Choice.spread τs v = xs)
  | [], ne, _, _ => absurd rfl ne
  | [τ], _, T, (x, ()) => by
    simp only [List.length_singleton, Nat.sub_self, Nat.le_zero, othersZero, and_true]
    constructor
    · rintro ⟨rfl, _⟩
      exact ⟨x, rfl, rfl⟩
    · rintro ⟨v, idx, _⟩
      simp only [Choice.index] at idx
      exact ⟨idx.symm, .inl idx.symm⟩
  | τ :: σ :: τs, _, 0, (x, xs) => by
    have rest := othersZero_below (T := 0) 1 (σ :: τs) xs (by omega)
    rw [show othersZero 0 0 (τ :: σ :: τs) (x, xs) ↔
      ((0 = 0 ∨ x = τ.zero) ∧ othersZero 0 1 (σ :: τs) xs) from Iff.rfl, rest]
    simp only [true_or, true_and, Nat.zero_le]
    constructor
    · intro zero
      exact ⟨.inl x, rfl, by rw [zero]; rfl⟩
    · rintro ⟨v | v, idx, spread⟩
      · simp only [Choice.spread, Prod.mk.injEq] at spread
        exact spread.2.symm
      · simp [Choice.index] at idx
  | τ :: σ :: τs, _, T + 1, (x, xs) => by
    have ih := spread_iff (σ :: τs) (by simp) T xs
    rw [show othersZero (T + 1) 0 (τ :: σ :: τs) (x, xs) ↔
      ((T + 1 = 0 ∨ x = τ.zero) ∧ othersZero (T + 1) (0 + 1) (σ :: τs) xs) from Iff.rfl,
      othersZero_succ 0 (σ :: τs) xs]
    simp only [Nat.add_one_ne_zero, false_or]
    simp only [List.length_cons] at ih ⊢
    constructor
    · rintro ⟨le, zx, rest⟩
      obtain ⟨y, idx, spread⟩ := ih.mp ⟨by omega, rest⟩
      exact ⟨.inr y, by simp [Choice.index, idx], by simp [Choice.spread, spread, zx]⟩
    · rintro ⟨v | v, idx, spread⟩
      · simp [Choice.index] at idx
      · simp only [Choice.index, Nat.add_right_cancel_iff] at idx
        simp only [Choice.spread, Prod.mk.injEq] at spread
        obtain ⟨le, rest⟩ := ih.mpr ⟨v, idx, spread.2⟩
        exact ⟨by omega, spread.1.symm, rest⟩

end Omegyu.Compile.Codec
