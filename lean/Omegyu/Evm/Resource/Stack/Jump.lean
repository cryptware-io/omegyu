import Omegyu.Evm.Resource.Stack.Advance

/-!
# Branch coverage

An untaken JUMPI need not supply a legal destination. Whenever the
destination can be taken it must be marked by the frame's decoder.
-/

namespace Omegyu.Evm.Gas.Stack

variable {image : Image} {x : State} {f : Frame} {op : Op} {limit : Nat} {next : List State}

private theorem resolved {v : Value} {addr : U256} {y : State}
    (code : image.Holds f) (word : v.Holds f.returndata.size addr)
    (ok : target image v x = some y) :
    f.jumpdests.getD addr.toNat false = true ∧ y = { x with pc := addr.toNat } := by
  unfold target at ok
  split at ok <;> try contradiction
  rename_i a
  change addr = a at word
  subst a
  split at ok <;> try contradiction
  cases ok
  exact ⟨code.dest _ (by assumption), rfl⟩

private theorem conditional {v cond : Value} {addr test : U256}
    (code : image.Holds f) (word : v.Holds f.returndata.size addr)
    (check : cond.Holds f.returndata.size test)
    (ok : branch image v cond x = some next) :
    if test = 0 then x ∈ next
    else f.jumpdests.getD addr.toNat false = true ∧ { x with pc := addr.toNat } ∈ next := by
  unfold branch at ok
  split at ok
  · cases ok
    have zero : test = 0 := by
      apply BitVec.eq_of_toNat_eq
      have := check.upper
      change test.toNat = 0
      omega
    rw [ite_eq_left zero]
    exact List.mem_singleton_self _
  · obtain ⟨y, choice, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨valid, rfl⟩ := resolved code word choice
    by_cases zero : test = 0
    · have low := check.lower
      rw [zero] at low
      simp [zero, show cond.lower = 0 by simpa using low]
    · rw [ite_eq_right zero]
      exact ⟨valid, by split <;> simp⟩

private theorem landed {pc : Nat} {xs : List U256} {vs : Values}
    (h : Holds image x f) (plain : op ≠ .gas) (rel : Related f.returndata.size vs xs)
    (member : { x with pc, values := vs } ∈ next) :
    Sound image next op limit (.next { f with pc, stack := xs }) := by
  apply Sound.advance
  intro g
  rw [observe, ite_eq_right plain]
  exact ⟨_, member, h.update (scene := f.toScene) _ rel h.limit⟩

theorem Holds.flow (h : Holds image x f) (decoded : opcode f = op)
    (ready : op.takes ≤ f.stack.length) (ok : Stack.flow image limit x op = some next) :
    Sound image next op limit (step f limits) := by
  change Op.decode f.msg.code f.pc = op at decoded
  unfold step
  simp only [decoded]
  clear decoded
  unfold Stack.flow at ok
  cases kind : op.kind <;> simp only [kind] at ok ⊢
  case operation =>
    obtain ⟨c, eff, succ⟩ := Option.bind_eq_some_iff.mp ok
    exact h.operate ready eff succ
  case counter =>
    have rel := h.stack.cons (v := .const (BitVec.ofNat 256 x.pc)) (x := BitVec.ofNat 256 f.pc)
      (congrArg (BitVec.ofNat 256) h.pc)
    rw [show f.pc + op.size = x.pc + op.size by rw [h.pc]]
    apply h.advance (scene := f.toScene) _ rel h.limit ok
    rintro rfl
    contradiction
  case move =>
    obtain ⟨vs, moved, go⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨xs, moved', rel⟩ := h.stack.move moved
    simp only [moved', h.pc]
    apply h.advance (scene := f.toScene) _ rel h.limit go
    rintro rfl
    contradiction
  case jump =>
    have eq : op = .jump := by cases op <;> cases kind; rfl
    subst op
    obtain ⟨dest, choice, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨valid, rfl⟩ := resolved h.code (h.stack.words 0) choice
    have rel := h.stack.drop 1
    cases stack : f.stack with
    | nil => simp [stack, Op.takes] at ready
    | cons a xs =>
      rw [stack] at valid rel
      change f.jumpdests.getD a.toNat false = true at valid
      simp only [valid, ↓reduceIte]
      exact landed h (by decide) rel (.head _)
  case jumpi =>
    have eq : op = .jumpi := by cases op <;> cases kind; rfl
    subst op
    have path := conditional h.code (h.stack.words 0) (h.stack.words 1) ok
    have rel := h.stack.drop 2
    cases stack : f.stack with
    | nil => simp [stack, Op.takes] at ready
    | cons a xs =>
      cases words : xs with
      | nil => simp [stack, words, Op.takes] at ready
      | cons b ys =>
        simp only [stack, words, Prague.word, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some] at path rel
        simp only [h.pc]
        split at path
        · rw [ite_eq_left (by assumption)]
          exact landed h (by decide) rel path
        · rw [ite_eq_right (by assumption), ite_eq_left path.1]
          exact landed h (by decide) rel path.2

end Omegyu.Evm.Gas.Stack
