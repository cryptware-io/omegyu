import Omegyu.Evm.Resource.Stack.Flow

/-!
# Checking the continuation of an instruction

The actual GAS opcode overwrites the placeholder left by the unmetered
machine. A call can resume with any result satisfying the reply ceiling.
-/

namespace Omegyu.Evm.Gas.Stack

variable {image : Image} {x : State} {f : Frame} {op : Op} {limit : Nat} {next : List State}

theorem go_ok (ok : go x = some next) : x.values.length ≤ 1024 ∧ next = [x] := by
  unfold go at ok
  split at ok <;> first | contradiction | exact ⟨by assumption, (Option.some.inj ok).symm⟩

theorem Holds.update (h : Holds image x f) (pc : Nat) {scene : Scene} {vs : Values}
    {xs : List U256} {n : Nat} (rel : Related scene.returndata.size vs xs)
    (bound : scene.returndata.size ≤ n) :
    Holds image ⟨x.input, pc, vs, n⟩ { f with pc, stack := xs, toScene := scene } :=
  ⟨⟨h.code.decode, h.code.dest⟩, h.args, rfl, rel, bound⟩

theorem Holds.advance (h : Holds image x f) (pc : Nat) {scene : Scene} {vs : Values}
    {xs : List U256} {n : Nat} (rel : Related scene.returndata.size vs xs)
    (bound : scene.returndata.size ≤ n) (ok : go ⟨x.input, pc, vs, n⟩ = some next)
    (gas : op = .gas → vs = .any :: vs.tail) :
    Sound image next op limit (f.advance limits pc scene xs) := by
  obtain ⟨room, rfl⟩ := go_ok ok
  change vs.length ≤ 1024 at room
  rw [rel.length] at room
  simp only [Frame.advance, limits, Limits.overflows, decide_eq_true_eq, Nat.not_lt.mpr room, ↓reduceIte]
  apply Sound.advance
  intro g
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  unfold observe
  split
  · rename_i eq
    have obs := rel.set 0 (Value.unknown _ (BitVec.ofNat 256 g))
    have same : vs.set 0 .any = vs := by
      conv => lhs; rw [gas eq]
      exact (gas eq).symm
    rw [same] at obs
    exact h.update pc obs bound
  · exact h.update pc rel bound

theorem Holds.operate (h : Holds image x f) (ready : op.takes ≤ f.stack.length)
    {c : Change} (eff : change x.input x.reply x.values op = some c)
    (ok : continueAt { x with pc := x.pc + op.size, values := x.values.drop op.takes }
      limit c = some next) :
    Sound image next op limit (f.operate limits op) := by
  have facts := model (b := f.block) (s := f.toScene) h.stack h.args h.limit ready eff
  have tail := h.stack.drop op.takes
  simp only [Frame.operate, operands?, ready, ↓reduceIte, h.pc]
  generalize limits.perform _ = e at facts ⊢
  cases facts with
  | returned => exact .returned _ (finished eff)
  | reverted => exact .reverted _ (finished eff)
  | @skip s same =>
    have rel : Related s.returndata.size _ _ := same.symm ▸ tail
    apply h.advance _ rel (by rw [same]; exact h.limit) ok
    rintro rfl
    cases eff
  | @push s v y same value =>
    have rel := tail.cons value
    rw [← same] at rel
    apply h.advance _ rel (by rw [same]; exact h.limit) ok
    rintro rfl
    cases eff
    rfl
  | @refused s empty =>
    have rel := (tail.expire s.returndata.size).cons (Value.unknown _ 0)
    exact h.advance _ rel (by rw [empty]; exact Nat.zero_le _) ok (fun _ => rfl)
  | @call msg world resume reply =>
    obtain ⟨_, rfl⟩ := go_ok ok
    apply Sound.invoke (invoked eff)
    intro o w bound
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    exact h.update (scene := (resume o w).2) _
      ((tail.expire _).cons (Value.unknown _ _)) (by rw [reply]; exact bound)

end Omegyu.Evm.Gas.Stack
