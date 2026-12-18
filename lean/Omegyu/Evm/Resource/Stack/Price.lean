import Omegyu.Evm.Resource.Stack.Access

/-!
# Refining Prague prices with facts about the current path

Slot and account warmth are independent. A new write pays the cold
surcharge once. A repeated write may be a no-op, dirty, a clean reset
or a clean set. The sentry applies even when the debit is only 100.
-/

namespace Omegyu.Evm.Gas.Stack.Access

open Prague

variable {s : Access} {j : Journal} {f : Frame} {env : Nat → U256}
  {w : World} {vs : Values}

def current (s : Access) (key : Atom) : Option Atom := do
  let (k, v) ← s.written
  guard (k = key)
  return v

/-- A premium of 19,900 is possible only for a clean zero becoming
nonzero. No assumption about the original transaction snapshot is needed. -/
def writeCost (old : Option Atom) (value : Atom) : Nat :=
  if old = some value then 100
  else if value = .lit 0 then 2900
  else match old with
    | some (.lit v) => if v = 0 then 20000 else 2900
    | _ => 20000

theorem write_bound {old : Option Atom} {o c : U256} {value : Atom}
    (known : ∀ v, old = some v → c = v.eval env) :
    write o c (value.eval env) ≤ writeCost old value := by
  unfold writeCost
  split
  · rename_i eq
    exact Nat.le_of_eq (by rw [write, ite_eq_left (.inl (known value eq))])
  split
  · rename_i zero
    subst value
    simp only [write, Atom.eval]
    grind
  split
  · rename_i v eq
    have same : c = v := known (.lit v) rfl
    subst c
    unfold write
    grind
  · unfold write
    grind

theorem Valid.current (h : s.Valid env j f) (k v : Atom) (eq : s.current k = some v) :
    f.world.sload f.msg.self (k.eval env) = v.eval env := by
  obtain ⟨⟨a,b⟩, found, check⟩ := Option.bind_eq_some_iff.mp eq
  by_cases same : a = k
  · subst a
    have eq : b = v := Option.some.inj (by simpa [guard] using check)
    subst b
    exact h.written _ _ found
  · simp [guard, same] at check
    cases check

def slotCost (s : Access) (vs : Values) (store : Bool) : Nat :=
  let k := s.name vs 0
  if store then
    max 2301 (writeCost (s.current k) (s.name vs 1) + if k ∈ s.slots then 0 else 2100)
  else if k ∈ s.slots then 100 else 2100

def accountCost (s : Access) (a : Atom) : Nat :=
  if a ∈ s.accounts then 100 else 2600

theorem Valid.account (h : s.Valid env j f) (rel : Related f.returndata.size vs f.stack)
    (i : Nat) : access j (destination (word f.stack i)) ≤ s.accountCost (s.name vs i) := by
  rw [← h.name rel i]
  have warm := h.accounts (s.name vs i)
  unfold accountCost access
  grind

/-- Any other instruction keeps its existing price bound. -/
def refineCost (s : Access) (vs : Values) (b : Nat) (upper : Nat → Nat) : Option Nat :=
  match b with
  | 0x54 => some (s.slotCost vs false)
  | 0x55 => some (s.slotCost vs true)
  | 0x31 | 0x3b | 0x3f => some (s.accountCost (s.name vs 0))
  | 0x3c => some (s.accountCost (s.name vs 0) + 3 * words (upper 3))
  | 0xf1 | 0xf2 => some (s.accountCost (s.name vs 1) +
      if upper 2 = 0 then 2600 else if b = 0xf1 then 34000 else 11600)
  | 0xf4 | 0xfa => some (s.accountCost (s.name vs 1) + 2600)
  | _ => none

theorem Valid.slot (h : s.Valid env j f) (rel : Related f.returndata.size vs f.stack) :
    (s.name vs 0) ∈ s.slots → (f.msg.self, word f.stack 0) ∈ j.slots := by
  intro warm
  rw [← h.name rel]
  exact h.slots _ warm

theorem Valid.write (h : s.Valid env j f) (rel : Related f.returndata.size vs f.stack)
    (o : U256) :
    Prague.write o (f.world.sload f.msg.self (word f.stack 0)) (word f.stack 1) +
      (if (f.msg.self, word f.stack 0) ∉ j.slots then 2100 else 0) ≤ s.slotCost vs true := by
  have cold := h.slot rel
  unfold slotCost
  dsimp only
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  apply Nat.add_le_add
  · rw [← h.name rel 0, ← h.name rel 1]
    exact write_bound (h.current _)
  · split <;> split <;> first | decide | exact absurd (cold (by assumption)) (by assumption)

theorem Valid.refine {upper : Nat → Nat} {n : Nat}
    (h : s.Valid env j f) (rel : Related f.returndata.size vs f.stack)
    (bound : ∀ i, (word f.stack i).toNat ≤ upper i)
    (b floor : Nat) (found : s.refineCost vs b upper = some n) :
    charge b floor (word f.stack) w j f ≤ n ∧ (if b = 0x55 then 2301 else 0) ≤ n := by
  have a := h.account rel 0
  have targetCost := h.account rel 1
  have load := Upper.lookup_le f.world j (destination (word f.stack 1))
  have vacant := Upper.empty_lookup f.world j (destination (word f.stack 1))
  have target := Nat.add_le_add targetCost load
  have zero : upper 2 = 0 → word f.stack 2 = 0 := by
    intro eq
    apply BitVec.eq_of_toNat_eq
    simpa [eq] using bound 2
  have size := bound 3
  have warm := h.slot rel
  unfold refineCost at found
  split at found <;> cases found
  all_goals try exact ⟨a, Nat.zero_le _⟩
  all_goals try exact ⟨target, Nat.zero_le _⟩
  all_goals try exact ⟨h.write rel _, Nat.le_max_left _ _⟩
  all_goals constructor
  all_goals try exact Nat.zero_le _
  all_goals simp only [charge, rounded, words, slotCost, Bool.false_eq_true, ↓reduceIte]
  all_goals first | omega | grind

/-- Change only local work. Keep the existing stack, memory, external
grant and replay guarantees. -/
def price (s : Access) (x : State) (op : Op) (a : Estimate) : Estimate :=
  match s.refineCost x.values (category op.opcode.toNat) x.upper with
  | none => a
  | some n => { a with work := n }

theorem price_invokes (s : Access) (x : State) (op : Op) (a : Estimate) :
    (s.price x op a).invokes = a.invokes := by unfold price; split <;> rfl

theorem Holds.priced {oracle : Oracle} {x : State} {op : Op} {a : Estimate} (h : s.Holds j f)
    (rel : Related f.returndata.size x.values f.stack) (decoded : opcode f = op)
    (coarse : Priced oracle w j f a) : Priced oracle w j f (s.price x op a) := by
  unfold price
  split
  · exact coarse
  rename_i n found
  obtain ⟨_, ok⟩ := h.valid
  rw [← decoded, (Prague.decoded f).1] at found
  obtain ⟨cost, minimum⟩ := ok.refine (w := w) rel (fun i => (rel.words i).upper)
    (classOf f) (Prague.minimum (byte f)) found
  exact ⟨⟨coarse.stack, coarse.ready, coarse.valid, coarse.memory,
    Upper.work_bound cost minimum⟩, coarse.child⟩

end Omegyu.Evm.Gas.Stack.Access
