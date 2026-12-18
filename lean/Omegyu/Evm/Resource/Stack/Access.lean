import Omegyu.Evm.Resource.Stack.Flow
import Omegyu.Evm.Law.Assemble

/-!
# Names for stack values and journal facts

Each produced word gets a fresh name. DUP copies the name even for an
unknown word such as a mapping hash. Distinct names do not prove that
two words differ. A literal instead names itself across independent
pushes. The names exist only in the analyzer.
-/

namespace Omegyu.Evm.Gas.Stack

inductive Atom where
  | lit (word : U256)
  | var (index : Nat)
  deriving DecidableEq, Repr, Inhabited

def Atom.eval (env : Nat → U256) : Atom → U256
  | .lit x => x
  | .var i => env i

/-- The last written value is useful even with an unknown transaction
original. An intervening write may alias it and replaces the fact. -/
structure Access where
  fresh : Nat := 0
  names : List Atom := []
  slots : List Atom := []
  accounts : List Atom := []
  written : Option (Atom × Atom) := none
  deriving Repr, Inhabited

namespace Access

variable {s : Access} {f t : Frame} {j j' : Journal} {env : Nat → U256}

/-- Facts are relative to a single frame. A callee, even one returning
successfully, need not preserve storage. -/
structure Valid (s : Access) (env : Nat → U256) (j : Journal) (f : Frame) : Prop where
  stack : s.names.map (Atom.eval env) = f.stack
  slots : ∀ k ∈ s.slots, (f.msg.self, k.eval env) ∈ j.slots
  accounts : ∀ a ∈ s.accounts, Prague.destination (a.eval env) ∈ j.accounts
  written : ∀ k v, s.written = some (k, v) → f.world.sload f.msg.self (k.eval env) = v.eval env

/-- Any assignment to unused names is possible. This supplies fresh
words without assuming different expressions have different results. -/
def Holds (s : Access) (j : Journal) (f : Frame) : Prop :=
  ∀ future : Nat → U256, ∃ env, (∀ i, s.fresh ≤ i → env i = future i) ∧ s.Valid env j f

theorem Holds.valid (h : s.Holds j f) : ∃ env, s.Valid env j f := by
  obtain ⟨env, _, ok⟩ := h (fun _ => 0)
  exact ⟨env, ok⟩

def name (s : Access) (vs : Values) (i : Nat) : Atom :=
  match get vs i with
  | .const w => .lit w
  | _ => s.names[i]?.getD (.lit 0)

theorem Valid.name {vs : Values} (h : s.Valid env j f)
    (rel : Related f.returndata.size vs f.stack) (i : Nat) :
    (s.name vs i).eval env = Prague.word f.stack i := by
  have ok := rel.words i
  unfold Access.name
  split
  · rename_i known
    rw [known] at ok
    exact Eq.symm (show Prague.word f.stack i = _ from ok)
  · rw [Prague.word, ← h.stack, List.getElem?_map]
    cases s.names[i]? <;> rfl

def extend (s : Access) (n : Nat) (tail : List Atom) : Access :=
  { s with fresh := s.fresh + n, names :=
    (List.range n).map (fun i => Atom.var (s.fresh + i)) ++ tail }

private theorem named {xs : List U256} {n : Nat} (h : ∀ i, i < xs.length →
    env (n + i) = xs[i]?.getD 0) :
    ((List.range xs.length).map (fun i => Atom.var (n + i))).map (Atom.eval env) = xs := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simpa [Atom.eval, List.getElem?_eq_getElem hi] using h i hi

theorem Holds.extend {tail : List Atom} {xs : List U256} (h : s.Holds j f)
    (stack : ∀ env, s.Valid env j f → t.stack = xs ++ tail.map (Atom.eval env))
    (same : t.msg.self = f.msg.self) (storage : t.world.accounts = f.world.accounts) :
    (s.extend xs.length tail).Holds j t := by
  intro future
  let input (i : Nat) := if i < s.fresh + xs.length then xs[i - s.fresh]?.getD 0 else future i
  obtain ⟨env, free, ok⟩ := h input
  refine ⟨env, fun i hi => ?_, ?_, ?_, ok.accounts, ?_⟩
  · change s.fresh + xs.length ≤ i at hi
    rw [free i (by omega)]
    exact ite_eq_right (by omega)
  · change (_ ++ tail).map _ = _
    rw [List.map_append, stack env ok]
    congr 1
    apply named
    intro i hi
    rw [free _ (by omega)]
    simp [input, hi]
  · rw [same]; exact ok.slots
  · intro k v known
    rw [same, World.sload, World.account, storage]
    exact ok.written k v known

def blank (n : Nat) : Access := ({} : Access).extend n []

theorem blank_holds (j : Journal) (f : Frame) : (blank f.stack.length).Holds j f := by
  have h : ({} : Access).Holds j { f with stack := [] } :=
    fun future => ⟨future, fun _ _ => rfl, rfl, by simp, by simp, by simp⟩
  exact h.extend (xs := f.stack) (tail := []) (by simp) rfl rfl

/-- Record only touches guaranteed by the instruction. Use a single live
write fact since a different symbolic key can name the very same slot. -/
def record (s : Access) (vs : Values) (op : Op) : Access :=
  let a := s.name vs 0
  match op with
  | .sload => { s with slots := a :: s.slots }
  | .sstore => { s with slots := a :: s.slots, written := some (a, s.name vs 1) }
  | .balance | .extcodesize | .extcodecopy | .extcodehash =>
    { s with accounts := a :: s.accounts }
  | _ => s

theorem record_names (s : Access) (vs : Values) (op : Op) :
    (s.record vs op).names = s.names := by cases op <;> rfl

/-- Only accounts, and only SSTORE, matter for this observation.
The transient store, logs, memory and return buffer are independent. -/
def stored (f : Frame) (op : Op) : World :=
  if op = .sstore then
    f.world.sstore f.msg.self (Prague.word f.stack 0) (Prague.word f.stack 1)
  else f.world

theorem Holds.record {w : World} {vs : Values} {op : Op} (h : s.Holds j f)
    (rel : Related f.returndata.size vs f.stack) (decoded : opcode f = op)
    (access : Accesses Fork.prague.spec w j f j') :
    (s.record vs op).Holds j' { f with world := stored f op } := by
  intro future
  obtain ⟨env, free, v⟩ := h future
  have same : (s.record vs op).fresh = s.fresh := by cases op <;> rfl
  have classEq : Prague.classOf f = Prague.category op.opcode.toNat := by
    unfold Prague.classOf
    rw [← (Prague.decoded f).1, decoded]
  refine ⟨env, same.symm ▸ free, by rw [record_names]; exact v.stack, ?_, ?_, ?_⟩
  · intro k mem
    apply (access.slots _ _).mpr
    change _ ∨ Prague.key (Prague.classOf f) _ _ = _
    unfold Access.record at mem
    split at mem
    all_goals try exact Or.inl (v.slots k mem)
    all_goals
      rcases List.mem_cons.mp mem with rfl | old
      · right
        rw [classEq, v.name rel]
        rfl
      · exact Or.inl (v.slots k old)
  · intro a mem
    apply (access.accounts _).mpr
    change _ ∨ Prague.touched (Prague.classOf f) _ = _ ∨ _
    unfold Access.record at mem
    split at mem
    all_goals try exact Or.inl (v.accounts a mem)
    all_goals
      rcases List.mem_cons.mp mem with rfl | old
      · right; left
        rw [classEq, v.name rel]
        rfl
      · exact Or.inl (v.accounts a old)
  · intro k x known
    change (stored f op).sload f.msg.self _ = _
    by_cases isWrite : op = .sstore
    · subst isWrite
      change some (s.name vs 0, s.name vs 1) = some (k, x) at known
      cases known
      rw [v.name rel, v.name rel]
      simp [stored, World.sload, World.sstore, World.account]
    · rw [stored, ite_eq_right isWrite]
      apply v.written
      have eq : (s.record vs op).written = s.written := by
        cases op <;> first | rfl | contradiction
      exact eq ▸ known

end Access
end Omegyu.Evm.Gas.Stack
