import Omegyu.Evm.Resource.Stack.Writes

/-!
# Learning an index bound from a taken comparison

A duplicate operand may survive the comparison and the branch. Use
stack names to find it. Keep the implication while the condition moves
under immediate pushes or is negated, and consume it only on an edge
where the program counter proves which branch was taken.
-/

namespace Omegyu.Evm.Gas.Stack

open Prague (word)
open Prague.Semantics

/-- A numeric comparison narrows an interval or a reply limit. It must
not replace a selector exclusion, a known literal or a choice by a
weaker interval. In particular binary dispatch preserves all exclusions. -/
def Value.atMost (n : Nat) : Value → Value
  | .range lo hi => .interval lo (min hi n)
  | .reply hi => .reply (min hi n)
  | v => v

theorem Value.Holds.atMost {bytes : Nat} {word : U256} {v : Value} {n : Nat}
    (valid : v.Holds bytes word) (le : word.toNat ≤ n) : (v.atMost n).Holds bytes word := by
  cases v with
  | range => exact Value.inside valid.1 (Nat.le_min.mpr ⟨valid.2, le⟩)
  | reply => exact ⟨valid.1, Nat.le_min.mpr ⟨valid.2, le⟩⟩
  | _ => exact valid

inductive Guard where
  | none
  | below (pos index ceiling : Nat) (zero : Bool)
  deriving Repr, Inhabited

namespace Guard

def Valid (xs : List U256) : Guard → Prop
  | .none => True
  | .below p i n zero =>
    ((word xs p == 0) = zero → (word xs (i + p + 1)).toNat ≤ n)

def compare (s : Access) (vs : Values) (left right : Nat) : Guard :=
  let key := s.name vs left
  let i := (s.names.drop 2).idxOf key
  if s.name vs (i + 2) = key then .below 0 i ((get vs right).upper - 1) false else .none

def next (test : Guard) (s : Access) (vs : Values) : Op → Guard
  | .lt => compare s vs 0 1
  | .gt => compare s vs 1 0
  | .iszero => match test with
    | .below 0 i n zero => .below 0 i n (!zero)
    | _ => .none
  | .push .. => match test with
    | .below p i n zero => .below (p+1) i n zero
    | _ => .none
  | _ => .none

def refine (test : Guard) (op : Op) (x y : State) : State :=
  match op, test, get x.values 0 with
  | .jumpi, .below 1 i n zero, .const addr =>
    if (zero && y.pc != addr.toNat) || (!zero && y.pc != x.pc + 1) then
      { y with values := y.values.set i ((get y.values i).atMost n) }
    else y
  | _, _, _ => y

variable {oracle : Oracle} {w : World} {d : Nat} {j j' : Journal} {f t : Frame}
  {image : Image} {s : Access} {x y : State} {op : Op} {test : Guard}

private theorem compare_valid {vs : Values} (h : Related f.returndata.size vs f.stack)
    (access : s.Holds j f) (left right : Nat) :
    Valid (Prague.Semantics.flag (decide ((word f.stack left).toNat < (word f.stack right).toNat))
      :: f.stack.drop 2) (compare s vs left right) := by
  unfold compare
  dsimp only
  split <;> try exact True.intro
  rename_i eq
  obtain ⟨env, valid⟩ := access.valid
  have same := congrArg (Atom.eval env) eq
  rw [valid.name h, valid.name h] at same
  intro nonzero
  have lt : (word f.stack left).toNat < (word f.stack right).toNat := by
    apply Classical.byContradiction
    intro no
    rw [show decide ((word f.stack left).toNat < (word f.stack right).toNat) = false from
      decide_eq_false no] at nonzero
    contradiction
  have hi := (h.words right).upper
  simp only [word, Nat.add_zero, List.getElem?_cons_succ, List.getElem?_drop] at same ⊢
  rw [Nat.add_comm 2, same]
  exact Nat.le_pred_of_lt (Nat.lt_of_lt_of_le lt hi)

private theorem outcome (decoded : opcode f = op) (reach : Follows oracle w d j f j' t)
    (kind : op = .lt ∨ op = .gt ∨ op = .iszero ∨ (∃ n v, op = .push n v) ∨ op = .jumpi) :
    effect f referenceGas op = .next t := by
  rw [← decoded, decode, ← instruction, ← agreement]
  cases reach with
  | next eq =>
    change step f limits = .next _ at eq
    rw [eq]
    change _ = Step.next (observe (opcode f) _ _)
    rw [decoded, observe, ite_eq_right (by rcases kind with rfl|rfl|rfl|⟨_,_,rfl⟩|rfl <;> simp)]
  | call eq =>
    change step f limits = .call _ at eq
    rw [agreement, instruction, ← decode, decoded] at eq
    rcases kind with rfl|rfl|rfl|⟨_,_,rfl⟩|rfl
    all_goals simp only [effect, one, two, push, pop, Prague.Semantics.next, jumpTo, fault] at eq
    all_goals repeat' first | contradiction | split at eq

theorem next_valid (h : Holds image x f) (access : s.Holds j f) (ok : test.Valid f.stack)
    (decoded : opcode f = op) (reach : Follows oracle w d j f j' t) :
    (test.next s x.values op).Valid t.stack := by
  cases op <;> try exact True.intro
  case lt | gt =>
    have after := outcome decoded reach (by simp)
    rcases hs : f.stack with _ | ⟨a, _ | ⟨b, xs⟩⟩ <;>
      simp only [effect, two, pop, Prague.Semantics.next, fault, hs] at after
    all_goals try contradiction
    split at after <;> cases after
    first
      | exact (hs ▸ compare_valid h.stack access 0 1 : Valid _ _)
      | exact (hs ▸ compare_valid h.stack access 1 0 : Valid _ _)
  case iszero =>
    have after := outcome decoded reach (by simp)
    rcases hs : f.stack with _ | ⟨a, xs⟩ <;>
      simp only [effect, one, pop, Prague.Semantics.next, fault, hs] at after
    all_goals try contradiction
    split at after <;> cases after
    rw [hs] at ok
    cases test with
    | none => trivial
    | below p i n zero =>
      cases p with
      | succ => trivial
      | zero =>
        intro eq
        apply ok
        change ((Prague.Semantics.flag (a == 0) == 0) = !zero) at eq
        change (a == 0) = zero
        cases z : (a == 0) <;> cases zero <;> rw [z] at eq <;> first | rfl | contradiction
  case push n v =>
    have after := outcome decoded reach (by simp)
    simp only [effect, push, Prague.Semantics.next, fault] at after
    split at after <;> cases after
    cases test <;> exact ok

theorem refine_sound (h : Holds image x f) (ok : test.Valid f.stack) (holds : Holds image y t)
    (decoded : opcode f = op) (reach : Follows oracle w d j f j' t) :
    Holds image (test.refine op x y) t := by
  unfold refine
  split <;> try exact holds
  rename_i i n zero addr target
  split <;> try exact holds
  rename_i pc
  have dest := h.stack.words 0
  rw [target] at dest
  change word f.stack 0 = addr at dest
  have after := outcome decoded reach (by simp)
  rcases hs : f.stack with _ | ⟨a, _ | ⟨b, xs⟩⟩ <;>
    simp only [effect, hs, pop, jumpTo, fault] at after
  all_goals try contradiction
  rw [hs] at dest ok
  change a = addr at dest
  rw [← holds.pc, ← h.pc, ← dest] at pc
  have facts : t.stack = xs ∧ (b == 0) = zero := by
    split at after
    · rename_i eq; cases after; cases zero <;> simp_all
    · rename_i ne
      split at after <;> cases after
      cases zero <;> simp_all
  have le : (word t.stack i).toNat ≤ n := by rw [facts.1]; exact ok facts.2
  have rel := holds.stack.set i ((holds.stack.words i).atMost le)
  have same : t.stack.set i (word t.stack i) = t.stack := by
    simp only [word]
    by_cases hi : i < t.stack.length
    · simp [hi]
    · exact List.set_eq_of_length_le (by omega)
  rw [same] at rel
  exact { holds with stack := rel }

end Guard
end Omegyu.Evm.Gas.Stack
