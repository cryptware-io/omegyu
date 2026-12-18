import Omegyu.Evm.Law.Bounds.Memory

/-!
# Resource checks of one decoded instruction

A memory refusal identifies a nonempty interval from the operation's
plan. A stack refusal requires exactly one more word from a full stack.
Every continuing frame stays within both bounds, even on call resumption.
-/

namespace Omegyu.Evm

namespace Limits

def Enough (l : Limits) (rs : List (Nat × Nat)) : Prop :=
  ∀ r ∈ rs, l.Covers r

variable {l : Limits}

theorem Enough.nil : l.Enough [] := by simp [Enough]

theorem Enough.head {r rs} (h : l.Enough (r :: rs)) : l.Covers r := h r (.head _)

theorem Enough.tail {r rs} (h : l.Enough (r :: rs)) : l.Enough rs :=
  fun _ mem => h _ (.tail _ mem)

theorem perform_eq {p : Plan} (h : l.Enough p.ranges) :
    l.perform p = unbounded.perform p := by
  cases p with
  | fault => rfl
  | reach rs k =>
    have all : rs.all l.allows = true :=
      List.all_eq_true.mpr fun r mem => (allows_iff _ _).mpr (h r mem)
    simp [perform, all, allows, unbounded]

theorem perform_refused {p : Plan} (h : ¬l.Enough p.ranges) :
    l.perform p = .halt (.failed .memoryLimit) := by
  cases p with
  | fault => exact (h .nil).elim
  | reach rs k =>
    have no : ¬rs.all l.allows = true :=
      fun all => h fun r mem => (allows_iff _ _).mp (List.all_eq_true.mp all r mem)
    exact ite_eq_right no

end Limits

variable {l : Limits}

/-- Bytes exposed to the caller. Exceptional halts return no data. -/
def Outcome.outputSize : Outcome → Nat
  | .returned data | .reverted data => data.size
  | .failed _ => 0

/-- Calls consume at least one operand, so the reply word can never
overflow the stack. Plain operations leave at most one new word. -/
private inductive Safe (bytes : Nat) (takes : Nat) : Effect → Prop where
  | halt {o} (ok : o.exhausted = false)
      (output : o.outputSize ≤ bytes) : Safe bytes takes (.halt o)
  | next {xs s} (count : xs.length ≤ 1) (size : s.memory.bytes.size = bytes) :
      Safe bytes takes (.next xs s)
  | invoke {msg w resume} (pop : 0 < takes)
      (size : ∀ o u, (resume o u).2.memory.bytes.size = bytes) : Safe bytes takes (.invoke msg w resume)

private theorem call {s : Scene} {o n bytes : Nat}
    (eq : Gas.Memory.grow s.memory.bytes.size (o, n) = bytes)
    {takes : Nat} (pop : 0 < takes) (msg : Message) (w : World) :
    Safe bytes takes (.call msg w s o n) := by
  subst bytes
  refine .invoke pop fun out u => ?_
  cases out <;> exact s.size_resumed _ _ _ _

private theorem create {s : Scene} {bytes takes : Nat}
    (eq : s.memory.bytes.size = bytes) (pop : 0 < takes)
    (msg : Message) (value : U256) (init : ByteArray) (salt : Option U256) :
    Safe bytes takes (.create msg s value init salt) := by
  subst bytes
  simp only [Effect.create]
  generalize Creation.address _ _ _ _ = target
  generalize s.world.beginCreation _ _ _ = st
  cases st <;> refine .invoke pop fun out u => ?_
  all_goals
    cases out with
    | failed fault => cases fault <;> rfl
    | reverted => rfl
    | returned =>
      simp only [Scene.afterCreate] <;> split <;> rfl

private theorem reach {bytes takes : Nat} {rs : List (Nat × Nat)} {k : Unit → Effect}
    (ok : Safe bytes takes (k ())) : Safe bytes takes (Limits.unbounded.perform (.reach rs k)) := by
  simpa [Limits.perform, Limits.unbounded, Limits.allows] using ok

private theorem word (w : U256) : w.toBytes.size = 32 := by
  rw [ByteArray.size, toBytes_data, List.size_toArray, List.length_map, List.length_range']

private theorem plan (op : Op) (msg : Message) (block : Block) (s : Scene) (args : List U256) :
    Safe (Gas.Memory.expand s.memory.bytes.size (op.plan msg block s args).ranges) op.takes
      (Limits.unbounded.perform (op.plan msg block s args)) := by
  cases op <;> dsimp only [Op.plan]
  all_goals try split
  all_goals
    first
    | apply reach
    | exact .halt rfl (Nat.zero_le _)
    | split <;> first
      | apply reach
      | exact .halt rfl (Nat.zero_le _)
      | split <;> first | apply reach | exact .halt rfl (Nat.zero_le _)
  all_goals dsimp only [Plan.ranges, Gas.Memory.expand, List.foldl_cons, List.foldl_nil]
  all_goals
    first
    | with_reducible apply Safe.next
      · first | exact Nat.le_refl 1 | exact Nat.zero_le _
      first
      | with_reducible rfl
      | simp only [Memory.size_write, Memory.size_touch, word, slicePadded_size] <;> rfl
    | with_reducible apply Safe.halt
      · rfl
      first
      | exact Nat.zero_le _
      | simp only [Outcome.outputSize, Memory.read, slicePadded_size]
        unfold Gas.Memory.grow Gas.words
        split <;> omega
    | with_reducible apply create
      · simp only [Memory.size_touch]
      · decide
    | with_reducible apply call
      · simp only [Memory.size_touch]
      · decide
    | split <;> first
      | with_reducible apply Safe.next
        · first | exact Nat.le_refl 1 | exact Nat.zero_le _
        first
        | simp only [Scene.size_resumed, Memory.size_touch]; done
        | subst_vars; rfl
        | simp only [Memory.size_write, Memory.size_touch, Memory.read, slicePadded_size,
            Memory.range] <;> split <;> rfl
      | with_reducible apply call
        · simp only [Memory.size_touch]
        · decide

/-- Both bounds hold on entry to a reachable instruction. -/
def Frame.Within (f : Frame) (l : Limits) : Prop :=
  l.Holds f.stack.length ∧ l.Stores f.memory

theorem Frame.enter_within (l : Limits) (b : Block) (msg : Message) (w : World) :
    (Frame.enter b msg w).Within l :=
  ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

inductive Step.Within (l : Limits) (bytes : Nat) : Step → Prop where
  | next {f : Frame} (valid : f.Within l)
      (size : f.memory.bytes.size = bytes) : Within l bytes (.next f)
  | halt {o} (regular : o.exhausted = false) (output : o.outputSize ≤ bytes) :
      Within l bytes (.halt o)
  | call {sub : Subcall} (valid : ∀ o w, (sub.resume o w).Within l)
      (size : ∀ o w, (sub.resume o w).memory.bytes.size = bytes) : Within l bytes (.call sub)

/-- Either an instruction continues within both limits or it is
stopped for a precise request, before the effect takes place. -/
inductive Checked (l : Limits) (f : Frame) (rs : List (Nat × Nat)) : Step → Step → Prop where
  | ok {s : Step} (room : l.Enough rs)
      (safe : s.Within l (Gas.Memory.expand f.memory.bytes.size rs)) : Checked l f rs s s
  | memory {s} (refused : ¬l.Enough rs) :
      Checked l f rs (.halt (.failed .memoryLimit)) s
  | stack {g : Frame} (full : l.stack = some f.stack.length)
      (growth : g.stack.length = f.stack.length + 1) (room : l.Enough rs) :
      Checked l f rs (.halt (.failed .stackOverflow)) (.next g)

variable {f : Frame} {rs : List (Nat × Nat)}

private theorem advance (h : f.Within l) (room : l.Enough rs)
    {pc : Nat} {s : Scene} {xs : List U256}
    (mem : s.memory.bytes.size = Gas.Memory.expand f.memory.bytes.size rs)
    (size : xs.length ≤ f.stack.length + 1) :
    Checked l f rs (f.advance l pc s xs) (f.advance .unbounded pc s xs) := by
  simp only [Frame.advance, Limits.overflows_unbounded, Bool.false_eq_true, ite_false]
  by_cases fits : l.Holds xs.length
  · rw [(l.overflows_iff _).mpr fits, ite_eq_right (by decide)]
    exact .ok room (.next ⟨fits, h.2.expand room mem⟩ mem)
  · unfold Limits.Holds at fits
    obtain ⟨cap, eq, over⟩ : ∃ cap, l.stack = some cap ∧ cap < xs.length := by
      cases e : l.stack <;> simp [e] at fits ⊢
      exact fits
    have before := h.1 cap eq
    have no : l.overflows xs.length = true := by simp [Limits.overflows, eq, over]
    rw [no, ite_eq_left rfl]
    exact .stack (eq.trans (congrArg some (by omega))) (show xs.length = _ by omega) room

private theorem operate (op : Op) (h : f.Within l) :
    Checked l f (op.requests f) (f.operate l op) (f.operate .unbounded op) := by
  simp only [Frame.operate, Op.requests]
  cases eq : operands? op.takes f.stack with
  | none => exact .ok .nil (.halt rfl (Nat.zero_le _))
  | some pair =>
    obtain ⟨args, rest⟩ := pair
    have len : op.takes + rest.length = f.stack.length := by
      unfold operands? at eq
      split at eq
      · cases eq
        rw [List.length_drop]
        omega
      · cases eq
    dsimp only
    by_cases room : l.Enough (op.plan f.msg f.block f.toScene args).ranges
    · rw [Limits.perform_eq room]
      have safe := plan op f.msg f.block f.toScene args
      generalize Limits.unbounded.perform _ = e at safe ⊢
      cases safe with
      | next count mem =>
        apply advance h room mem
        rw [List.length_append]
        omega
      | halt ok output => exact .ok room (.halt ok output)
      | invoke pop mem =>
        refine .ok room (.call (fun o w => ⟨?_, h.2.expand room (mem o w)⟩) mem)
        intro cap eq
        have before := h.1 cap eq
        simp only [List.length_cons]
        omega
    · rw [Limits.perform_refused room]
      exact .memory room

private theorem move {op : Op} {xs : List U256} (ok : op.move f.stack = some xs) :
    xs.length ≤ f.stack.length + 1 := by
  cases op <;> simp only [Op.move] at ok <;> try contradiction
  case pop =>
    cases e : f.stack <;> rw [e] at ok <;> simp at ok
    subst xs
    simp; omega
  case dup =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ok
    simp
  case swap =>
    cases e : f.stack <;> rw [e] at ok <;> try contradiction
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ok
    simp

private theorem shorter {xs : List U256} (h : f.Within l) (len : xs.length ≤ f.stack.length)
    (pc : Nat) : ({ f with pc, stack := xs } : Frame).Within l :=
  ⟨fun cap eq => Nat.le_trans len (h.1 cap eq), h.2⟩

/-- A checked instruction cannot fabricate an exhaustion fault. -/
theorem step_checked (h : f.Within l) :
    Checked l f f.requests (step f l) (step f .unbounded) := by
  simp only [Frame.requests, step]
  generalize Op.decode _ _ = op
  cases kind : op.kind with
  | counter => exact advance h .nil rfl (Nat.le_refl _)
  | move =>
    cases e : op.move f.stack with
    | none => exact .ok .nil (.halt rfl (Nat.zero_le _))
    | some xs => exact advance h .nil rfl (move e)
  | operation => exact operate op h
  | jump | jumpi =>
    dsimp only
    split <;> repeat' first
      | exact .ok .nil (.halt rfl (Nat.zero_le _))
      | refine .ok .nil (.next (shorter h ?_ _) rfl); simp_all only [List.length_cons]; omega
      | split

end Omegyu.Evm
