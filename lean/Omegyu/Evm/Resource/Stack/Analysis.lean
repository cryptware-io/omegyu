import Omegyu.Evm.Resource.Stack.Jump
import Omegyu.Evm.Resource.Stack.Cells
import Omegyu.Evm.Resource.Stack.Guard
import Omegyu.Evm.Resource.Stack.Price
import Omegyu.Evm.Resource.Stack.Live

/-!
# Concrete analysis of Prague bytecode

A reply bound applies to a child even if it reverts or calls back.
No state of the parent is assumed to survive except its own frame.
Omitting the final aligned offset broke `Represents.alternatives`.
The control passed.
-/

namespace Omegyu.Evm.Gas.Stack

variable {image : Image} {x : State} {f : Frame} {op : Op} {next : List State}
  {oracle : Oracle} {w : World} {d : Nat} {j : Journal} {a : Estimate}

/-- A joint bound on return bytes and child spending. -/
structure Replies (oracle : Oracle) where
  bound : Tariff
  sound : ∀ {op vs w d f sub warm o u j' l xs g k}, opcode f = op →
    Related f.returndata.size vs f.stack → step f limits = .call sub → g ≤ k →
    Fork.Settlement oracle f warm (enter g w d f warm (Fork.prague.spec.action f) sub)
      o u j' l xs →
    g - l ≤ (bound op vs k).spent ∧ o.outputSize ≤ (bound op vs k).output

private theorem Sound.valid {limit : Nat} {s : Step} (ok : Sound image next op limit s)
    (found : opcode f = op) : Fork.fault .prague f s = false := by
  cases ok with
  | advance | invoke => rfl
  | returned _ kind | reverted _ kind =>
    have no : Fork.prague.spec.action f = .plain := by
      change Prague.request f = _
      rw [Prague.request, Prague.classOf, ← (Prague.decoded f).1, found]
      cases op <;> cases kind <;> rfl
    simp [Fork.fault, no]

private theorem Sound.classifies {limit : Nat} (found : opcode f = op)
    (ok : Sound image next op limit (step f limits)) : Classifies .prague f (terminal op) := by
  intro o warm n result after closed
  change step f limits = _ at after
  rw [after] at ok
  cases ok with
  | returned data kind =>
    unfold Fork.Closed at closed
    split at closed
    · obtain ⟨_, _, rfl, _⟩ := closed; exact kind
    · cases closed; exact kind
  | reverted data kind =>
    have isRevert : op = .revert := by cases op <;> cases kind; rfl
    have no : Fork.prague.spec.action f = .plain := by
      change Prague.request f = _
      rw [Prague.request, Prague.classOf, ← (Prague.decoded f).1, found, isRevert]
      rfl
    rw [Fork.Closed, no] at closed
    cases closed
    exact kind

private theorem Sound.follows (replies : Replies oracle) {k : Nat}
    (ok : Sound image next op (replies.bound op x.values k).output (step f limits))
    (h : Holds image x f) (found : opcode f = op)
    (price : Reserved .prague w j f a) (grant : a.calls = some k)
    {j' t} (reach : Follows oracle w d j f j' t) : Reached image next t := by
  cases reach with
  | next after access remaining =>
    change step f limits = _ at after
    rw [after] at ok
    cases ok with
    | advance cont => subst op; exact cont remaining
  | call after access available settled =>
    change step f limits = _ at after
    rw [after] at ok
    cases ok with
    | invoke _ cont =>
      exact cont _ _ (replies.sound found h.stack after (price.child available _ grant) settled).2

theorem sound (replies : Replies oracle) (h : Holds image x f)
    (result : inspect image replies.bound x = some (a, next)) :
    (∀ sub, step f limits = .call sub → a.invokes ∧ Prague.Upper.consumes (opcode f)) ∧
    Classifies .prague f (terminal (image.read x.pc)) ∧ Priced oracle w j f a ∧
    ∀ {j' t}, Follows oracle w d j f j' t → Reached image next t := by
  let op := image.read x.pc
  simp only [inspect, guard, bind, Option.bind, pure] at result
  split at result <;> try contradiction
  rename_i checked
  split at checked <;> try contradiction
  rename_i check
  have found : opcode f = op := by
    change Op.decode f.msg.code f.pc = op
    rw [h.pc]
    exact h.code.decode _ check.1
  have ready : op.takes ≤ f.stack.length := by rw [← h.stack.length]; exact check.2
  dsimp only at result
  split at result <;> try contradiction
  rename_i k grant
  dsimp only at result
  split at result <;> try contradiction
  rename_i successors after
  cases result
  have ok := h.flow found ready after
  have price : Reserved .prague w j f (x.cost op) :=
    Prague.Upper.priced found (Nat.le_of_eq h.stack.length.symm)
      (fun i => (h.stack.words i).upper) ready (ok.valid found)
  refine ⟨?_, ok.classifies found, ⟨⟨price.stack, price.ready, price.valid, price.memory, price.work⟩, ?_⟩, ?_⟩
  · intro sub call
    rw [call] at ok
    cases ok with
    | invoke asked _ =>
      refine ⟨?_, found.symm ▸ asked⟩
      change (x.cost op).invokes = true
      simp [State.cost, Prague.Upper.estimate, asked]
  · intro sub warm depth o u j' l xs after available settled n eq
    cases eq
    exact (replies.sound found h.stack after (price.child available _ grant) settled).1
  exact fun reach => ok.follows replies h found price grant reach

/-- The ordinary value analysis and the facts tied to a journal are
separate. Ordinary values still describe a stack after any callback. -/
structure Tracked extends State where
  access : Access := {}
  copied : Slice := {}
  cells : Cells := {}
  test : Guard := .none
  deriving Repr, Inhabited

deriving instance DecidableEq for Input, State, Access, Slice, Guard, Tracked
deriving instance Hashable for Value, Access, Cells

namespace Tracked

/-- Incoming paths can merge at destinations. Only hash fields that
distinguish common alternatives. A hit checks the entire state. -/
def joins (image : Image) : Analysis.Index Tracked where
  key x := if image.marked x.pc then
    some (hash (x.pc, x.values, x.access, x.cells, x.reply)) else none
  same := inferInstance

def atJoin (image : Image) (x : Tracked) : Tracked :=
  if image.marked x.pc then { x with access := x.access.compact } else x

def Represents (image : Image) (x : Tracked) (j : Journal) (f : Frame) : Prop :=
  Holds image x.toState f ∧ x.access.Holds j f ∧ x.copied.Holds f.memory ∧ x.cells.Holds f.memory ∧ x.test.Valid f.stack

theorem Represents.atJoin {x : Tracked} (h : Represents image x j f) :
    (x.atJoin image).Represents image j f := by
  unfold Tracked.atJoin
  split
  · exact ⟨h.1, h.2.1.compact, h.2.2⟩
  · exact h

def advance (x : Tracked) (op : Op) (calls : Bool) (y : State) : Tracked :=
  let access := x.access.follow x.values op calls y.values.length
  let guard := x.test.next x.access x.values op
  let y := x.test.refine op x.toState y
  let cells := x.cells.update x.values (writes op)
  let copied := x.copied.update x.values (writes op)
  if calls then ⟨y, access, copied, cells, guard⟩ else
  match Slice.mode op with
  | .unchanged => ⟨y, access, x.copied, x.cells, guard⟩
  | .forget => ⟨y, access, copied, cells, guard⟩
  | .copy => ⟨y, access, Slice.capture x.toState, cells, guard⟩
  | .load => ⟨x.cells.refine x.toState (x.copied.refine x.toState y), access, x.copied, x.cells, guard⟩

theorem advance_sound {x : Tracked} {y : State} {op : Op} {invokes : Bool} {j' t}
    (h : Represents image x j f) (ok : Holds image y t) (decode : opcode f = op)
    (calls : ∀ sub, step f limits = .call sub → invokes)
    (reach : Follows oracle w d j f j' t) : Represents image (x.advance op invokes y) j' t := by
  have access := h.2.1.follow h.1.stack decode calls reach
  rw [← ok.stack.length] at access
  have changed := writes_sound decode reach
  have cells := h.2.2.2.1.update h.1.stack changed
  have copied := h.2.2.1.update h.1.stack changed
  have valid := Guard.next_valid h.1 h.2.1 h.2.2.2.2 decode reach
  have ok := Guard.refine_sound h.1 h.2.2.2.2 ok decode reach
  unfold advance
  dsimp only
  split
  · exact ⟨ok, access, copied, cells, valid⟩
  rename_i quiet
  have mem := Access.memory decode calls (Bool.eq_false_iff.mpr quiet) reach
  cases kind : Slice.mode op <;> rw [kind] at mem
  · have same : t.memory = f.memory := mem
    exact ⟨ok, access, same.symm ▸ h.2.2.1, same.symm ▸ h.2.2.2.1, valid⟩
  · exact ⟨ok, access, copied, cells, valid⟩
  · exact ⟨ok, access, Slice.copied (t := t) h.1 mem, cells, valid⟩
  · have loaded := Slice.loaded h.2.2.1 h.1 ok mem
    have word := Cells.loaded h.2.2.2.1 h.1 loaded.1 mem
    exact ⟨word.1, access, loaded.2, word.2, valid⟩

def choose (x : Tracked) (a : U256) : Tracked :=
  { x with values := x.values.set 0 (.const a) }

def alternatives (x : Tracked) : List Tracked :=
  match get x.values 0 with
  | .aligned lo hi =>
    (List.range' lo (hi + 1 - lo)).map fun i => x.choose (BitVec.ofNat 256 (32 * i))
  | _ => [x]

theorem Represents.alternatives {x : Tracked} (h : Represents image x j f) :
    ∃ y ∈ x.alternatives, Represents image y j f := by
  unfold Tracked.alternatives
  split
  · rename_i a b eq
    have hx := h.1.stack.words 0
    rw [eq] at hx
    obtain ⟨i, lo, hi, value⟩ := hx
    refine ⟨x.choose (Prague.word f.stack 0), List.mem_map.mpr ⟨i, ?_, ?_⟩, ?_⟩
    · simp only [List.mem_range'_1]; omega
    · rw [← value, BitVec.ofNat_toNat]; rfl
    · have rel := h.1.stack.set (v := .const (Prague.word f.stack 0)) 0 rfl
      rw [show f.stack.set 0 (Prague.word f.stack 0) = f.stack by cases f.stack <;> rfl] at rel
      exact ⟨{ h.1 with stack := rel }, h.2⟩
  · exact ⟨_, .head _, h⟩

def inspect (image : Image) (bound : Tariff) (x : Tracked) :
    Option (Estimate × List Tracked) := do
  let (a, next) ← Stack.inspect image bound x.toState
  let op := image.read x.pc
  let successors := next.flatMap fun y => (x.advance op a.invokes y).alternatives
  return (x.access.price x.toState op a, successors.map (atJoin image))

theorem sound (replies : Replies oracle) {x : Tracked} {next : List Tracked}
    (h : Represents image x j f)
    (result : inspect image replies.bound x = some (a, next)) :
    (∀ sub, step f limits = .call sub → a.invokes ∧ Prague.Upper.consumes (opcode f)) ∧
    Classifies .prague f (terminal (image.read x.pc)) ∧ Priced oracle w j f a ∧
    ∀ {j' t}, Follows oracle w d j f j' t → ∃ y ∈ next, Represents image y j' t := by
  obtain ⟨⟨coarse, succ⟩, found, eq⟩ := Option.bind_eq_some_iff.mp result
  cases eq
  obtain ⟨calls, final, price, follow⟩ := Stack.sound (w := w) (j := j) (d := d) replies h.1 found
  have decode : opcode f = image.read x.pc := by
    unfold Stack.inspect at found
    obtain ⟨_, test, _⟩ := Option.bind_eq_some_iff.mp found
    unfold guard at test
    split at test <;> try contradiction
    rename_i check
    change Op.decode f.msg.code f.pc = _
    rw [h.1.pc]
    exact h.1.code.decode _ check.1
  refine ⟨?_, final, h.2.1.priced h.1.stack decode price, ?_⟩
  · rw [Access.price_invokes]
    exact calls
  · intro j' t reach
    obtain ⟨y, mem, ok⟩ := follow reach
    have rep := advance_sound h ok decode (fun sub step => (calls sub step).1) reach
    obtain ⟨z, member, valid⟩ := rep.alternatives
    exact ⟨_, List.mem_map_of_mem (List.mem_flatMap.mpr ⟨y, mem, member⟩), valid.atJoin⟩

end Tracked

def analysis (image : Image) (replies : Replies oracle) : Analysis Tracked oracle where
  index := some (Tracked.joins image)
  holds x _ _ := Tracked.Represents image x
  inspect := Tracked.inspect image replies.bound
  terminal x := terminal (image.read x.pc)
  sound h _ found := (Tracked.sound replies h found).2

end Omegyu.Evm.Gas.Stack
