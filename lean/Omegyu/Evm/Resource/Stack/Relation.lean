import Omegyu.Evm.Resource.Stack.Value

/-!
# Stack simulation

The concrete and abstract stacks have equal lengths. All stack moves
use the machine's own polymorphic implementation.
-/

namespace Omegyu.Evm.Gas.Stack

abbrev Values := List Value

def get (vs : Values) (i : Nat) : Value := vs[i]?.getD .any

structure Related (bytes : Nat) (vs : Values) (xs : List U256) : Prop where
  length : vs.length = xs.length
  words : ∀ i, (get vs i).Holds bytes (Prague.word xs i)

variable {n : Nat} {vs vs' : Values} {xs : List U256} {v : Value} {x : U256}

namespace Related

theorem nil : Related n [] [] :=
  ⟨rfl, fun i => by simp only [get, Prague.word, List.getElem?_nil, Option.getD_none]; exact Value.unknown ..⟩

theorem cons (h : Related n vs xs) (head : v.Holds n x) :
    Related n (v :: vs) (x :: xs) := by
  refine ⟨by simp [h.length], ?_⟩
  rintro (_ | i)
  · exact head
  · exact h.words i

theorem drop (h : Related n vs xs) (k : Nat) : Related n (vs.drop k) (xs.drop k) := by
  refine ⟨by simp [h.length], fun i => ?_⟩
  simpa only [get, Prague.word, List.getElem?_drop] using h.words (k + i)

theorem set (h : Related n vs xs) (i : Nat) (value : v.Holds n x) :
    Related n (vs.set i v) (xs.set i x) := by
  refine ⟨by simp [h.length], fun k => ?_⟩
  simp only [get, Prague.word, List.getElem?_set, h.length]
  split
  · split
    · exact value
    · exact Value.unknown ..
  · exact h.words k

theorem expire (h : Related n vs xs) (m : Nat) : Related m (vs.map Value.expire) xs := by
  refine ⟨by simp [h.length], fun i => ?_⟩
  have valid := (h.words i).expire m
  simp only [get, List.getElem?_map] at *
  cases e : vs[i]? <;> simp only [e, Option.map_some, Option.map_none, Option.getD_some,
    Option.getD_none] at valid ⊢ <;> exact valid

theorem lookup (h : Related n vs xs) {i : Nat} (known : vs[i]? = some v) :
    ∃ x, xs[i]? = some x ∧ v.Holds n x := by
  have lt : i < xs.length := h.length ▸ (List.getElem?_eq_some_iff.mp known).choose
  exact ⟨_, List.getElem?_eq_getElem lt, by
    simpa only [get, Prague.word, known, List.getElem?_eq_getElem lt, Option.getD_some]
      using h.words i⟩

theorem move (h : Related n vs xs) {op : Op} (ok : op.move vs = some vs') :
    ∃ xs', op.move xs = some xs' ∧ Related n vs' xs' := by
  unfold Op.move at ok
  split at ok <;> try contradiction
  · cases xs with
    | nil => have := h.length; simp at this
    | cons y ys =>
      cases ok
      exact ⟨ys, rfl, h.drop 1⟩
  · rename_i i _
    obtain ⟨deep, eq, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨y, found, same⟩ := h.lookup eq
    exact ⟨_, by simp [Op.move, found], h.cons same⟩
  · cases xs with
    | nil => have := h.length; simp at this
    | cons y ys =>
      obtain ⟨deep, eq, rfl⟩ := Option.map_eq_some_iff.mp ok
      have tail := h.drop 1
      simp only [List.drop_succ_cons, List.drop_zero] at tail
      obtain ⟨z, found, same⟩ := tail.lookup eq
      exact ⟨_, by simp [Op.move, found, Prague.word], (tail.set _ (h.words 0)).cons same⟩

end Related

end Omegyu.Evm.Gas.Stack
