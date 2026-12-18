import Omegyu.Compile.Lower

/-!
# Reasoning about the translation's monad

`LowerM.Sat x g Q`: run from the state `g`, the translation step `x`, when
it succeeds, ends in a state at or after `g` (names, join points and
scratch only grow; the slots stay) and its result and that state satisfy
`Q`.  A step that fails satisfies everything, so a theorem about the code
of a contract assumes only that the contract compiled.  The lemmas below
take a step apart by its structure, so that a proof about a translation
function never unfolds `StateT`.
-/

namespace Omegyu.Compile

/-- One state of the translation is at or before another. -/
structure Lowering.Le (g g' : Lowering) : Prop where
  vars : g.nextVar ≤ g'.nextVar
  joins : g.nextJoin ≤ g'.nextJoin
  scratch : g.scratch ≤ g'.scratch
  slots : g'.slots = g.slots

namespace Lowering.Le

theorem refl (g : Lowering) : g.Le g := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl⟩

theorem trans {g₁ g₂ g₃ : Lowering} (a : g₁.Le g₂) (b : g₂.Le g₃) : g₁.Le g₃ :=
  ⟨Nat.le_trans a.vars b.vars, Nat.le_trans a.joins b.joins, Nat.le_trans a.scratch b.scratch,
    b.slots.trans a.slots⟩

end Lowering.Le

/-- What holds after a translation step from a state, when it succeeds. -/
def LowerM.Sat {α : Type} (x : LowerM α) (g : Lowering) (Q : α → Lowering → Prop) : Prop :=
  ∀ a g', x.run g = .ok (a, g') → g.Le g' ∧ Q a g'

namespace LowerM.Sat

variable {α β : Type} {g : Lowering}

theorem mono {x : LowerM α} {Q Q' : α → Lowering → Prop} (weaker : ∀ a g', Q a g' → Q' a g')
    (sat : Sat x g Q) : Sat x g Q' := fun a g' run => by
  obtain ⟨le, q⟩ := sat a g' run
  exact ⟨le, weaker a g' q⟩

/-- `Q` with the knowledge that the state is at or after `g`. -/
theorem le {x : LowerM α} {Q : α → Lowering → Prop}
    (sat : Sat x g fun a g' => g.Le g' → Q a g') : Sat x g Q := fun a g' run => by
  obtain ⟨le, q⟩ := sat a g' run
  exact ⟨le, q le⟩

theorem pure' {a : α} {Q : α → Lowering → Prop} (q : Q a g) : Sat (pure a) g Q := by
  intro a' g' run
  simp only [StateT.run_pure] at run
  cases run
  exact ⟨.refl _, q⟩

theorem bind {x : LowerM α} {f : α → LowerM β} {Q : β → Lowering → Prop}
    (sat : Sat x g fun a g₁ => Sat (f a) g₁ Q) : Sat (x >>= f) g Q := by
  intro b g' run
  simp only [StateT.run_bind] at run
  cases first : x.run g with
  | error e => rw [first] at run; cases run
  | ok r =>
    obtain ⟨a, g₁⟩ := r
    rw [first] at run
    obtain ⟨le₁, rest⟩ := sat a g₁ first
    obtain ⟨le₂, q⟩ := rest b g' run
    exact ⟨le₁.trans le₂, q⟩

theorem throw' {e : String} {Q : α → Lowering → Prop} : Sat (throw e : LowerM α) g Q := by
  intro a g' run
  cases run

theorem freshVar' {Q : Ir.Var → Lowering → Prop}
    (q : Q g.nextVar { g with nextVar := g.nextVar + 1 }) : Sat freshVar g Q := by
  intro v g' run
  cases run
  exact ⟨⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩, q⟩

theorem freshJoin' {Q : Ir.Join → Lowering → Prop}
    (q : Q g.nextJoin { g with nextJoin := g.nextJoin + 1 }) : Sat freshJoin g Q := by
  intro v g' run
  cases run
  exact ⟨⟨Nat.le_refl _, Nat.le_succ _, Nat.le_refl _, rfl⟩, q⟩

theorem reserve' {extent : Nat} {Q : Unit → Lowering → Prop}
    (q : Q () { g with scratch := max g.scratch extent }) : Sat (reserve extent) g Q := by
  intro u g' run
  cases run
  exact ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, rfl⟩, q⟩

theorem get' {Q : Lowering → Lowering → Prop} (q : Q g g) : Sat (get : LowerM Lowering) g Q := by
  intro a g' run
  cases run
  exact ⟨.refl _, q⟩

/-- A step that reads the state is the step for the state it reads. -/
theorem bind_get {f : Lowering → LowerM β} {Q : β → Lowering → Prop} (sat : Sat (f g) g Q) :
    Sat (get >>= f) g Q :=
  bind (get' sat)

theorem ite' {p : Prop} [Decidable p] {x y : LowerM α} {Q : α → Lowering → Prop}
    (onTrue : p → Sat x g Q) (onFalse : ¬ p → Sat y g Q) : Sat (if p then x else y) g Q := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact onTrue h
  · simp only [h, ↓reduceIte]; exact onFalse h

/-- A step that compares or stores a fixed array's count succeeds only for
a count below `2 ^ 256`. -/
theorem counted' {n : Nat} {x : LowerM α} {Q : α → Lowering → Prop}
    (sat : n < 2 ^ 256 → Sat x g Q) : Sat (counted n x) g Q :=
  ite' sat fun _ => throw'

end LowerM.Sat

end Omegyu.Compile
