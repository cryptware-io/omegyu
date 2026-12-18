import Omegyu.Evm.Resource.Depth

/-!
# How large can a reply be?

A bytecode frame pays for every byte it returns or reverts with. The
last instruction's memory is in the ledger even when a child has run
in between. A synthetic reply needs its own size contract.
-/

namespace Omegyu.Evm.Fork

open Gas

variable {oracle : Oracle} {w : World} {j : Journal} {f : Frame} {o : Outcome}
  {g d l k : Nat} {out : Answer g (active f)}

private theorem halt_output (h : Height f) (ok : Admitted .prague w j f g)
    (after : step f limits = .halt o) : o.outputSize ≤ 32 * prague.spec.memory f := by
  let q := quote w j f ((prague.arguments f).mpr ok.1)
  rw [← (prague.instruction q h).allocation]
  have size := (q.expansion.least _).mp (Nat.le_refl _)
  have room : Memory.expand f.memory.bytes.size f.requests ≤ 32 * q.expansion.size :=
    Memory.expand_le.mpr size
  have checked := step_checked h.inside
  rw [after] at checked
  generalize step f .unbounded = u at checked
  cases checked with
  | memory | stack => exact Nat.zero_le _
  | ok _ safe =>
    cases safe with
    | halt _ le => exact Nat.le_trans le room

private theorem closed_output {x : Exit l} (closed : Closed .prague f o j x) :
    x.visible.outputSize ≤ o.outputSize := by
  unfold Closed at closed
  split at closed
  · obtain ⟨_, _, rfl, _⟩ := closed
    exact Nat.zero_le _
  · cases o <;> cases closed <;> exact Nat.le_refl _

private theorem same_output {m : Nat} {x : Exit l} {y : Exit m}
    (same : (⟨l, x⟩ : (n : Nat) × Exit n) = ⟨m, y⟩) :
    x.visible.outputSize = y.visible.outputSize :=
  congrArg (fun p : (n : Nat) × Exit n => p.2.visible.outputSize) same

private theorem failed_output {x : Exit l} (bad : failed x = true) :
    x.visible.outputSize = 0 := by cases x <;> first | contradiction | rfl

/-- Only this frame's memory can be returned to its caller. A larger
allocation by a descendant does not increase this limit. -/
theorem run_output (h : Height f)
    (done : run oracle w (g+1) g (Nat.lt_succ_self _) d j f h = .ok out)
    (room : ∀ e ∈ out.ledger.events.own d, e.size ≤ k) :
    out.result.visible.outputSize ≤ 32 * k := by
  induction g using Nat.strongRecOn generalizing j f with
  | ind g ih =>
    have less := Nat.lt_succ_self g
    rcases execution less h done with ⟨ok, first⟩ | ⟨_, burned⟩
    · rw [first.cons, History.own_cons] at room
      cases after : step f limits prague.isa.decode prague.isa.plan with
      | halt o =>
        obtain ⟨_, _, warm, _, closed⟩ := termination less h done ok after
        exact Nat.le_trans (closed_output closed)
          (Nat.le_trans (halt_output h ok after) (Nat.mul_le_mul_left 32 (room _ (.head _))))
      | next t =>
        have pos := local_positive h ok (by simp [after])
        have paid := grant_funded h ok
        obtain ⟨_, _, j', _, ht, rest, run, suffix, eq⟩ := transition less h done ok after
        rw [← same_output eq]
        rw [suffix, List.nil_append] at room
        exact ih _ (by omega) ht run fun e mem => room e (.tail _ mem)
      | call sub =>
        have pos := local_positive h ok (by simp [after])
        have paid := grant_funded h ok
        obtain ⟨warm, _, o, u, j', left, bill, _, ht, rest, run, suffix, eq⟩ :=
          invocation less h done ok after
        have charged := bill.remaining
        rw [← same_output eq]
        rw [suffix, History.own_append] at room
        exact ih _ (by omega) ht run fun e mem =>
          room e (.tail _ (List.mem_append.mpr (.inr mem)))
    · rw [failed_output burned.2.1]
      exact Nat.zero_le _

/-- Only externally supplied replies are assumed to fit the ceiling.
This includes native calls, which do not run bytecode. -/
def ReplyBound (oracle : Oracle) (limit : Nat → Nat) : Prop :=
  ∀ {g k} (r : Request g) {reply}, g ≤ k → oracle r = some reply →
    reply.result.visible.outputSize ≤ limit k

theorem simulate_bound (limit : Nat → Nat) : ReplyBound (simulate .prague) limit :=
  by intro g k r reply le given; cases given

private def length (body : Answer g 0) : Nat := body.result.visible.outputSize

private theorem deposit_output (body : Answer g 0) :
    (body.deposit .prague).result.visible.outputSize ≤ body.result.visible.outputSize := by
  obtain ⟨l, result, bill⟩ := body
  cases result with
  | failed | reverted => exact Nat.le_refl _
  | returned =>
    change length _ ≤ _
    simp only [Answer.deposit]
    split <;> first | exact Nat.zero_le _ | split <;> first | exact Nat.zero_le _ | exact Nat.le_refl _

private theorem installed_output (created : Bool) (body : Answer g 0)
    (ok : body.result.visible.outputSize ≤ k) :
    (if created then body.deposit .prague else body).result.visible.outputSize ≤ k := by
  cases created
  · exact ok
  · exact Nat.le_trans (deposit_output body) ok

theorem child_output {limit : Nat → Nat} (external : ReplyBound oracle limit)
    {r : Request g} {child : Answer g 0} (paid : Child oracle r child) (le : g ≤ k) :
    child.result.visible.outputSize ≤ max (32 * Memory.capacity k) (limit k) := by
  unfold Child at paid
  split at paid
  · have src := source paid
    unfold Source at src
    split at src
    · obtain ⟨reply, given, rfl⟩ := src
      exact Nat.le_trans (external r le given) (Nat.le_max_right _ _)
    obtain ⟨body, rfl, run⟩ := src
    apply installed_output
    split at run
    · rw [run.2.2]
      exact Nat.zero_le _
    · obtain ⟨actual, done, trace, same⟩ := run
      rw [← same_output same]
      have covered := (Bounds.universal body.ledger le).2
      rw [← trace] at covered
      exact Nat.le_trans (run_output _ done fun e mem =>
        (covered e (List.mem_filter.mp mem).1).2) (Nat.le_max_left _ _)
  · rename_i reply given
    rw [paid]
    apply installed_output
    exact Nat.le_trans (external r le given) (Nat.le_max_right _ _)

end Omegyu.Evm.Fork
