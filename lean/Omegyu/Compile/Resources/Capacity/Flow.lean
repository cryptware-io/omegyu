import Omegyu.Compile.Resources.Capacity.Range
import Omegyu.Evm.Resource.Stack.Relation

/-!
# Incoming arguments at local continuations

Each jump contributes a bound on the allocation cursor and each actual
argument. Combine the incoming bounds before inspecting a continuation.
An absent argument or an unknown cursor must remain unconstrained.
-/

namespace Omegyu.Compile.Capacity

open Evm.Gas

structure Arrival where
  args : List Stack.Value
  heap : Ceiling

def widen (x y : Stack.Value) : Stack.Value :=
  if x = y then x else .range (min x.lower y.lower) (max x.upper y.upper)

def Arrival.merge (a b : Arrival) : Arrival :=
  ⟨a.args.zipWith widen b.args, max <$> a.heap <*> b.heap⟩

def Arrival.add (a : Arrival) : Option Arrival → Option Arrival
  | none => some a
  | some b => some (a.merge b)

def Arguments (xs : List Stack.Value) (ys : List U256) : Prop :=
  ∀ i, (Stack.get xs i).Holds 0 (Evm.Prague.word ys i)

def Arrival.Holds (a : Arrival) (ys : List U256) (cursor : Nat) : Prop :=
  Arguments a.args ys ∧ Below a.heap cursor

theorem Arrival.Holds.merge {a b : Arrival} {ys : List U256} {cursor : Nat}
    (h : a.Holds ys cursor ∨ b.Holds ys cursor) : (a.merge b).Holds ys cursor := by
  constructor
  · intro i
    have either : (Stack.get a.args i).Holds 0 (Evm.Prague.word ys i) ∨
        (Stack.get b.args i).Holds 0 (Evm.Prague.word ys i) :=
      h.imp (fun ha => ha.1 i) (fun hb => hb.1 i)
    simp only [Arrival.merge, Stack.get, List.getElem?_zipWith] at *
    cases ax : a.args[i]? <;> cases bx : b.args[i]? <;> try exact Stack.Value.unknown ..
    simp only [ax, bx, Option.getD_some] at either
    simp only [Option.getD_some, widen]
    split
    · rename_i eq
      rw [eq] at either ⊢
      exact either.elim id id
    · rcases either with lo | hi
      · exact ⟨Nat.le_trans (Nat.min_le_left ..) lo.lower, Nat.le_trans lo.upper (Nat.le_max_left ..)⟩
      · exact ⟨Nat.le_trans (Nat.min_le_right ..) hi.lower, Nat.le_trans hi.upper (Nat.le_max_right ..)⟩
  · intro n eq
    simp only [Arrival.merge, Seq.seq] at eq
    cases ax : a.heap <;> cases bx : b.heap <;> simp [ax, bx] at eq
    subst n
    exact h.elim (fun ha => Nat.le_trans (ha.2 _ ax) (Nat.le_max_left ..))
      (fun hb => Nat.le_trans (hb.2 _ bx) (Nat.le_max_right ..))

/-- Safety concerns the origin of the outcome. A deliberate panic in
the DSL or a callee's revert data can contain the exact same bytes. -/
def Safe (o : Ir.Outcome) : Prop := ∀ d, o = .limited d → ¬d.Exceeds


def Accepts (a : Option Arrival) (k : Ir.Target) : Prop :=
  ∀ ⦃x ys⦄ ⦃m : Ir.Machine⦄, a = some x → x.Holds ys m.heap → Safe (k ys m)

theorem Accepts.add {a : Arrival} {b : Option Arrival} {k : Ir.Target}
    (h : Accepts (a.add b) k) : Accepts (some a) k ∧ Accepts b k := by
  cases b with
  | none => exact ⟨h, by intro _ _ _ eq; contradiction⟩
  | some b =>
    constructor <;> rintro x ys m eq held <;> cases eq
    · exact h rfl (Arrival.Holds.merge (.inl held))
    · exact h rfl (Arrival.Holds.merge (.inr held))

structure Flow where
  jumps : Std.HashMap Ir.Join Arrival := {}
  returns : Option Arrival := none

def Flow.jump (f : Flow) (j : Ir.Join) (a : Arrival) : Flow :=
  { f with jumps := f.jumps.alter j a.add }

def Flow.set (f : Flow) (j : Ir.Join) (a : Option Arrival) : Flow :=
  { f with jumps := f.jumps.alter j (fun _ => a) }

structure Resolved (f : Flow) (s : Ir.Scope) : Prop where
  joins : ∀ j, Accepts f.jumps[j]? (s.joins j)
  back : Accepts f.returns s.back

theorem Resolved.jump {f : Flow} {s : Ir.Scope} {j : Ir.Join} {a : Arrival}
    (h : Resolved (f.jump j a) s) : Resolved f s ∧ Accepts (some a) (s.joins j) := by
  have atJump := h.joins j
  simp only [Flow.jump, Std.HashMap.getElem?_alter, beq_self_eq_true, ↓reduceIte] at atJump
  refine ⟨⟨fun i => ?_, h.back⟩, atJump.add.1⟩
  by_cases eq : i = j
  · subst i; exact atJump.add.2
  · simpa [Flow.jump, Std.HashMap.getElem?_alter, Ne.symm eq] using h.joins i

theorem Resolved.restore {f : Flow} {s : Ir.Scope} {j : Ir.Join} {saved : Option Arrival}
    (target : Ir.Target) (h : Resolved (f.set j saved) s)
    (body : Accepts f.jumps[j]? target) :
    Resolved f { s with joins := fun i => if i = j then target else s.joins i } ∧
    Accepts saved (s.joins j) := by
  refine ⟨⟨fun i => ?_, h.back⟩, by simpa [Flow.set] using h.joins j⟩
  dsimp only
  split
  · subst i; exact body
  · rename_i ne; simpa [Flow.set, Std.HashMap.getElem?_alter, Ne.symm ne] using h.joins i

theorem Resolved.opened {f : Flow} {s : Ir.Scope} {j : Ir.Join} {target : Ir.Target}
    (h : Resolved (f.set j none) { s with joins := fun i => if i = j then target else s.joins i })
    (saved : Accepts f.jumps[j]? (s.joins j)) : Resolved f s := by
  refine ⟨fun i => ?_, h.back⟩
  by_cases eq : i = j
  · subst i; exact saved
  · simpa [Flow.set, Std.HashMap.getElem?_alter, eq, Ne.symm eq] using h.joins i

end Omegyu.Compile.Capacity
