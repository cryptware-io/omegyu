import Omegyu.Evm.Resource.Stack.Access
import Omegyu.Evm.Resource.Stack.Copy

/-!
# Transporting stack names through a Prague step

The untouched suffix keeps its identities. A stack move reorders them
using the machine's own polymorphic operation. After external execution
the analyzer forgets the current storage value and journal facts.
-/

namespace Omegyu.Evm.Gas.Stack.Access

variable {f t : Frame} {j j' : Journal} {op : Op} {w : World}

private def Preserves (f : Frame) (op : Op) : Effect → Prop
  | .next head s => s.world.accounts = (stored f op).accounts ∧
      Slice.EffectOf f s.memory (head ++ f.stack.drop op.takes) (Slice.mode op)
  | _ => True

private theorem perform (rs : List (Nat × Nat)) (k : Unit → Effect) :
    limits.perform (.reach rs k) = k () := by
  simp [Limits.perform, limits, List.all_eq_true, Limits.allows]

set_option maxHeartbeats 1200000 in
private theorem localEffects (f : Frame) (op : Op) :
    Preserves f op
      (limits.perform (op.plan f.msg f.block f.toScene (f.stack.take op.takes))) := by
  cases op
  case sstore =>
    rcases hs : f.stack with _ | ⟨a, _ | ⟨b, xs⟩⟩ <;> cases static : f.msg.static <;>
      simp [Op.plan, Op.takes, Preserves, static, stored, Prague.word, Limits.perform, hs,
        Slice.mode, Slice.EffectOf]
  case calldatacopy =>
    rcases hs : f.stack with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩ <;>
      simp [Op.plan, Op.takes, Preserves, stored, Slice.mode, Slice.EffectOf, hs, Prague.word,
        Limits.perform, limits, Limits.allows]
  case mload =>
    rcases hs : f.stack with _ | ⟨a, xs⟩ <;>
      simp [Op.plan, Op.takes, Preserves, stored, Slice.mode, Slice.EffectOf, hs, Prague.word,
        Evm.Memory.range, Limits.perform, limits, Limits.allows]
  all_goals simp only [Op.plan]
  all_goals repeat' first
    | rw [perform]
    | split
  all_goals simp [Preserves, stored, Slice.mode, Slice.EffectOf, World.tstore, Limits.perform,
    Effect.call, Effect.create, Scene.resumed]

/-- Shape of an ordinary successor. Values computed by the operation
are deliberately opaque. -/
private structure Shape (f t : Frame) (op : Op) : Prop where
  self : t.msg.self = f.msg.self
  world : t.world.accounts = (stored f op).accounts
  memory : Slice.EffectOf f t.memory t.stack (Slice.mode op)
  stack : if op.kind = .move then op.move f.stack = some t.stack
    else ∃ head, t.stack = head ++ f.stack.drop op.takes

private theorem shape (decoded : opcode f = op) (after : step f limits = .next t) :
    Shape f t op := by
  change Op.decode f.msg.code f.pc = op at decoded
  simp only [step, decoded] at after
  cases kind : op.kind <;> rw [kind] at after
  case operation =>
    have h := localEffects f op
    by_cases ready : op.takes ≤ f.stack.length <;>
      simp only [Frame.operate, operands?, ready, ↓reduceIte] at after
    case neg => contradiction
    generalize limits.perform _ = effect at after h
    cases effect <;> try contradiction
    simp only [Frame.advance] at after
    split at after <;> cases after
    refine ⟨rfl, h.1, h.2, ?_⟩
    simp only [kind, reduceCtorEq, ↓reduceIte]
    exact ⟨_, rfl⟩
  case counter =>
    have eq : op = .pc := by cases op <;> cases kind; rfl
    subst eq
    simp only [Frame.advance] at after
    split at after <;> cases after
    exact ⟨rfl, rfl, rfl, by simp [Op.kind, Op.takes]; exact ⟨[_], rfl⟩⟩
  case move =>
    have plain : op ≠ .sstore := by rintro rfl; contradiction
    simp only at after
    split at after <;> try contradiction
    rename_i xs moved
    simp only [Frame.advance] at after
    split at after <;> cases after
    have unchanged : Slice.mode op = .unchanged := by cases op <;> cases kind <;> rfl
    exact ⟨rfl, by rw [stored, ite_eq_right plain], by rw [unchanged]; rfl,
      by rw [ite_eq_left kind]; exact moved⟩
  case jump =>
    have eq : op = .jump := by cases op <;> cases kind; rfl
    subst eq
    repeat' first | split at after | contradiction
    cases after
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp_all [Op.kind, Op.takes]
  case jumpi =>
    have eq : op = .jumpi := by cases op <;> cases kind; rfl
    subst eq
    repeat' first | split at after | contradiction
    all_goals cases after; refine ⟨rfl, rfl, rfl, ?_⟩; simp_all [Op.kind, Op.takes]

/-- Transport a suffix and assign fresh names to new stack elements. -/
def advance (s : Access) (vs : Values) (op : Op) (height : Nat) : Access :=
  let seen := s.record vs op
  if op.kind = .move then
    { seen with names := (op.move s.names).getD [] }
  else
    let tail := s.names.drop op.takes
    seen.extend (height - tail.length) tail

private theorem Shape.advance {s : Access} {vs : Values}
    (step : Shape f t op) (h : s.Holds j f)
    (rel : Related f.returndata.size vs f.stack) (decoded : opcode f = op)
    (access : Accesses Fork.prague.spec w j f j') :
    (s.advance vs op t.stack.length).Holds j' t := by
  have updated := h.record rel decoded access
  have shape := step.stack
  unfold Access.advance
  dsimp only
  split
  · rename_i move
    rw [ite_eq_left move] at shape
    intro future
    obtain ⟨env, free, ok⟩ := updated future
    have same : s.names.map (Atom.eval env) = f.stack := by
      simpa only [record_names] using ok.stack
    rw [← same, Op.move_map] at shape
    obtain ⟨xs, moved, eq⟩ := Option.map_eq_some_iff.mp shape
    refine ⟨env, free, ?_, ?_, ok.accounts, ?_⟩
    · change ((op.move s.names).getD []).map _ = t.stack
      rw [moved]
      exact eq
    · rw [step.self]; exact ok.slots
    · intro k v known
      rw [step.self, World.sload, World.account, step.world]
      exact ok.written k v known
  · rename_i regular
    rw [ite_eq_right regular] at shape
    obtain ⟨xs, eq⟩ := shape
    have len : t.stack.length - (s.names.drop op.takes).length = xs.length := by
      obtain ⟨_, initial⟩ := h.valid
      rw [eq, List.length_append, ← initial.stack, List.length_drop, List.length_map,
        List.length_drop, Nat.add_sub_cancel]
    rw [len]
    refine updated.extend (xs := xs) ?_ step.self step.world
    intro env ok
    have same := ok.stack
    simp only [record_names] at same
    rw [eq, List.map_drop, same]

private theorem observed (decoded : opcode f = op) (after : step f limits = .next t)
    (gas : Nat) : Shape f (observe (opcode f) gas t) op := by
  rw [decoded, observe]
  split
  · rename_i eq
    subst eq
    change Op.decode f.msg.code f.pc = .gas at decoded
    simp only [step, decoded, Op.kind] at after
    change f.advance limits _ f.toScene (_ :: f.stack) = .next t at after
    unfold Frame.advance at after
    split at after <;> cases after
    exact ⟨rfl, rfl, rfl, by simp [Op.kind, Op.takes]; exact ⟨[_], rfl⟩⟩
  · exact shape decoded after

theorem memory {oracle : Oracle} {d : Nat} {invokes : Bool}
    (decoded : opcode f = op) (calls : ∀ sub, step f limits = .call sub → invokes)
    (quiet : invokes = false) (after : Follows oracle w d j f j' t) :
    Slice.EffectOf f t.memory t.stack (Slice.mode op) := by
  cases after with
  | call invoked => simp [quiet] at calls; exact absurd invoked (calls _)
  | next next access remaining => exact (observed decoded next remaining).memory

/-- A load gives an exact name to the current value even for an unknown
key and a completely unknown initial world. -/
def load (s : Access) (vs : Values) : Access :=
  let loaded := s.record vs .sload
  { loaded with
    fresh := s.fresh + 1
    names := .var s.fresh :: s.names.drop 1
    written := some (s.name vs 0, .var s.fresh) }

theorem Holds.load {s : Access} {vs : Values} (h : s.Holds j f)
    (rel : Related f.returndata.size vs f.stack) (decoded : opcode f = .sload)
    (access : Accesses Fork.prague.spec w j f j')
    (after : step f limits = .next t) :
    (s.load vs).Holds j' t := by
  change Op.decode f.msg.code f.pc = .sload at decoded
  simp only [step, decoded, Op.kind, Frame.operate, operands?, Op.takes] at after
  have stack : t.stack = f.world.sload f.msg.self (Prague.word f.stack 0) :: f.stack.drop 1 ∧
      t.world = f.world ∧ t.msg = f.msg := by
    cases hs : f.stack with
    | nil => simp [hs] at after; contradiction
    | cons x xs =>
      simp [hs, Op.plan, perform, Frame.advance] at after
      split at after <;> cases after
      exact ⟨rfl, rfl, rfl⟩
  intro future
  let value := f.world.sload f.msg.self (Prague.word f.stack 0)
  obtain ⟨env, free, ok⟩ := h (fun i => if i = s.fresh then value else future i)
  have head : env s.fresh = value := by rw [free _ (by exact Nat.le_refl _), ite_eq_left rfl]
  refine ⟨env, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change s.fresh + 1 ≤ i at hi
    rw [free _ (by omega), ite_eq_right (by omega)]
  · change (Atom.var s.fresh :: s.names.drop 1).map (Atom.eval env) = _
    rw [List.map_cons, List.map_drop, ok.stack, Atom.eval, head, stack.1]
  · intro k mem
    rw [stack.2.2]
    apply (access.slots _ _).mpr
    rcases List.mem_cons.mp mem with rfl | old
    · right
      change Prague.key (Prague.classOf f) _ _ = _
      change opcode f = .sload at decoded
      rw [Prague.classOf, ← (Prague.decoded f).1, decoded, ok.name rel]
      rfl
    · exact Or.inl (ok.slots _ old)
  · exact fun a mem => (access.accounts _).mpr (.inl (ok.accounts _ mem))
  · intro k v known
    change some (s.name vs 0, Atom.var s.fresh) = some (k, v) at known
    cases known
    rw [stack.2.1, stack.2.2, ok.name rel]
    exact head.symm

/-- No promise about journal or state crosses a foreign call. -/
def follow (s : Access) (vs : Values) (op : Op) (invokes : Bool) (height : Nat) : Access :=
  if invokes then blank height else
  if op = .sload then s.load vs else s.advance vs op height

theorem Holds.follow {s : Access} {vs : Values} {oracle : Oracle} {d : Nat} {invokes : Bool}
    (h : s.Holds j f) (rel : Related f.returndata.size vs f.stack) (decoded : opcode f = op)
    (calls : ∀ sub, step f limits = .call sub → invokes)
    (after : Follows oracle w d j f j' t) :
    (s.follow vs op invokes t.stack.length).Holds j' t := by
  unfold Access.follow
  split
  · exact blank_holds _ _
  rename_i quiet
  cases after with
  | call invoked => exact absurd (calls _ invoked) quiet
  | next next access remaining =>
    change step f limits = _ at next
    change (if op = .sload then s.load vs else
      s.advance vs op (observe (opcode f) remaining _).stack.length).Holds _ (observe (opcode f) _ _)
    split
    · rename_i eq
      subst eq
      simp only [decoded, observe, reduceCtorEq, ↓reduceIte]
      exact h.load rel decoded access next
    · exact (observed decoded next remaining).advance h rel decoded access

end Omegyu.Evm.Gas.Stack.Access
