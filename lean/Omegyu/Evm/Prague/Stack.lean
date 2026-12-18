import Omegyu.Evm.Prague.Format.Law

/-!
# Stack height for arbitrary bytecode

The right side is the stack effect in the Prague byte table.
The left side is a concrete successor of the interpreter, including
the continuation of a call with an arbitrary outcome.
-/

namespace Omegyu.Evm.Prague

private def Sends (n : Nat) : Effect → Prop
  | .halt _ => True
  | .next xs _ => xs.length = n
  | .invoke .. => n = 1

private theorem pushHeight : ∀ n : Fin 33, (stack (Op.push n 0).opcode.toNat).2 = 1 := by
  decide +kernel

private theorem logHeight : ∀ n : Fin 5, (stack (Op.log n).opcode.toNat).2 = 0 := by
  decide +kernel

private theorem leaves (op : Op) (msg : Message) (b : Block) (s : Scene) (xs : List U256) :
    Sends (stack op.opcode.toNat).2 (Limits.unbounded.perform (op.plan msg b s xs)) := by
  cases op
  case push n v => exact (pushHeight n).symm
  case' log n => rw [logHeight n]
  all_goals dsimp only [Op.plan]
  all_goals repeat' first | exact True.intro | rfl | split
  all_goals simp [Limits.perform, Limits.allows, Limits.unbounded, Effect.call, Effect.create]
  all_goals repeat' first | exact True.intro | rfl | split

private theorem operate (f : Frame) (op : Op) :
    Leaves (f.stack.length - op.takes + (stack op.opcode.toNat).2) (f.operate .unbounded op) := by
  by_cases ready : op.takes ≤ f.stack.length <;>
    simp only [Frame.operate, operands?, ready, Frame.advance, Limits.overflows_unbounded,
    Bool.false_eq_true, ↓reduceIte]
  · have h := leaves op f.msg f.block f.toScene (f.stack.take op.takes)
    generalize Limits.unbounded.perform _ = effect at h ⊢
    cases effect with
    | halt => trivial
    | next xs s =>
      change xs.length = _ at h
      simp [Leaves, h, Nat.add_comm]
    | invoke =>
      change _ = 1 at h
      simp [Leaves, h]
  · exact True.intro

private theorem dupHeight :
    ∀ n : Fin 16, (stack (Op.dup n).opcode.toNat).2 = n.val + 2 := by decide +kernel

private theorem swapHeight :
    ∀ n : Fin 16, (stack (Op.swap n).opcode.toNat).2 = n.val + 2 := by decide +kernel

private theorem moving {op : Op} {xs ys : List U256} (move : op.move xs = some ys) :
    ys.length = xs.length - op.takes + (stack op.opcode.toNat).2 := by
  unfold Op.move at move
  split at move
  · cases move
    rfl
  · rename_i n stack
    obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp move
    have := (List.getElem?_eq_some_iff.mp found).choose
    rw [dupHeight, Op.takes, List.length_cons]
    omega
  · rename_i n top rest
    obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp move
    have := (List.getElem?_eq_some_iff.mp found).choose
    rw [swapHeight, Op.takes, List.length_cons, List.length_set, List.length_cons]
    omega
  · contradiction

private theorem canonical_stack : ∀ b : Fin 256, stack (canonical b.val) = stack b.val := by
  decide +kernel

def height (f : Frame) : Nat :=
  let io := stack (byte f)
  f.stack.length - io.1 + io.2

/-- One inversion of the opcode classification supplies all control-flow
cases. Arithmetic, calls and stack moves keep their general rules. -/
private theorem control (op : Op) :
    match op.kind with
    | .counter => op = .pc
    | .jump => op = .jump
    | .jumpi => op = .jumpi
    | _ => True := by
  cases op <;> first | exact True.intro | rfl

theorem height_unbounded (f : Frame) : Leaves (height f) (step f .unbounded) := by
  have stackEq : stack (Gas.opcode f).opcode.toNat = stack (byte f) := by
    rw [(decoded f).1]
    exact canonical_stack ⟨byte f, UInt8.toNat_lt _⟩
  have goal : height f =
      f.stack.length - (Gas.opcode f).takes + (stack (Gas.opcode f).opcode.toNat).2 := by
    rw [stackEq, (decoded f).2.2.1]
    rfl
  rw [goal]
  simp only [Gas.opcode, Gas.Instructions.prague, step]
  generalize Op.decode _ _ = op
  have branch := control op
  generalize op.kind = kind at branch ⊢
  cases kind with
  | operation => exact operate f op
  | move =>
    cases e : op.move f.stack with
    | none => exact True.intro
    | some ys =>
      simp only [Frame.advance, Limits.overflows_unbounded, Bool.false_eq_true, ↓reduceIte, Leaves]
      exact moving e
  | counter =>
    change op = .pc at branch
    subst op
    simp only [Frame.advance, Limits.overflows_unbounded, Bool.false_eq_true, ↓reduceIte]
    rfl
  | jump | jumpi =>
    all_goals
      dsimp only at branch
      subst op
      dsimp only
      split <;> repeat' first | exact True.intro | rfl | split
    all_goals simp only [*]; rfl

theorem height_step (f : Frame) (h : f.stack.length ≤ 1024) :
    Leaves (height f) (step f Gas.limits) := by
  have valid : f.Within Gas.limits := by
    constructor
    · simpa [Limits.Holds, Gas.limits] using h
    · simp [Limits.Stores, Gas.limits]
  have ok := step_checked valid
  have unbounded := height_unbounded f
  generalize step f Gas.limits = s at ok ⊢
  generalize step f .unbounded = u at ok unbounded
  cases ok with
  | ok => exact unbounded
  | memory | stack => trivial

end Omegyu.Evm.Prague
