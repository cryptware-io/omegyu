import Omegyu.Evm.Fork.Execution

/-!
# The child and the continuation of a metered call

The grant is fixed by the independent Prague price. A refusal spends
none of it. A collision spends all of it. Entered children contribute
either a local execution or an explicit external bill. Only successful
effects survive in the continuation's journal.
-/

namespace Omegyu.Evm.Fork

open Gas

variable {fork : Fork} {oracle : Oracle fork} {w : World} {j : Journal} {f : Frame} {g d n : Nat}

def grant (fork : Fork) (f : Frame) (available : Nat) : Nat :=
  let maximum := available - available / 64
  match fork.spec.action f with
  | .call asked value => min maximum asked + if value then 2300 else 0
  | .create _ => maximum
  | _ => 0

/-- Every admissible split hands the child the protocol grant and
retains exactly the remainder of the caller's budget. -/
theorem forwarding (fork : Fork) (q : Quote w j f fork.isa) (h : Height f) {g : Nat}
    (s : Split g q.own q.terms.action) :
    s.grant = grant fork f (g - fork.spec.debit w j f) ∧ q.own + s.grant + s.held = g := by
  have ok := fork.instruction q h
  refine ⟨?_, s.paid⟩
  rw [s.assigned, ← ok.charge]
  unfold Quote.upfront grant
  rw [ok.action]
  cases fork.spec.action f with
  | call asked value => cases value <;> simp [Action.forward, Action.stipend, cap, Nat.min_comm]
  | _ => simp [Action.forward, Action.stipend, cap]

/-- A foreign creation answer supplies execution up to code deposit.
A locally executed child includes deposit in its bill. -/
def Child (oracle : Oracle fork) (r : Request g fork) (out : Answer g 0) : Prop :=
  match oracle r with
  | none => Gas.execute oracle r = .ok out
  | some reply =>
    let billed := reply.answer (r.msg.codeAddress.getD r.msg.self)
    out = if r.msg.codeAddress.isNone then billed.deposit fork else billed

/-- A child interpreter starts with the original transaction snapshot. -/
private theorem original_eq {sub : Subcall} {a : Action} {r : Request g fork} {rollback : Journal}
    (entry : enter g w d f j a sub fork = .run r rollback) : r.original = w := by
  unfold enter at entry
  dsimp only at entry
  repeat' first | split at entry | contradiction
  all_goals cases entry; rfl

private theorem child {k : Smaller g} (same : ∀ b lt, k b lt = run oracle w (b + 1) b (Nat.lt_succ_self b))
    {r : Request n fork} (snapshot : r.original = w) {lt : n < g} {out : Answer n 0}
    (result : resolve oracle k lt r = .ok out) :
    Child oracle r (if r.msg.codeAddress.isNone then out.deposit fork else out) := by
  unfold Child
  unfold resolve at result
  split
  · rename_i localOnly
    simp only [localOnly] at result
    by_cases native : r.native
    · rw [ite_eq_left native] at result
      cases result
    rw [ite_eq_right native] at result
    unfold Gas.execute
    simp only [native, Bool.false_eq_true, ↓reduceIte, snapshot]
    have eq : start k lt r =
        start (run oracle w (n + 1)) (Nat.lt_succ_self _) r := by
      unfold start
      rw [same]
    rw [eq] at result
    simp only [result, bind, Except.bind, pure, Except.pure]
  · rename_i reply supplied
    simp only [supplied, pure, Except.pure] at result
    cases result
    rfl

/-- The child's contribution, its visible effects, and the gas it
returns. A refused call has no child instruction. -/
inductive Settlement (oracle : Oracle fork) (f : Frame) (warm : Journal) :
    Entry g fork → Outcome → World → Journal → Nat → History → Prop where
  | refused : Settlement oracle f warm .refused (.failed .callDepth) f.world warm g []
  | collision (rollback) :
      Settlement oracle f warm (.collision rollback) (.reverted .empty) f.world rollback 0 [.fee g]
  | completed {r rollback} {sub : Answer g 0} (priced : Child oracle r sub) :
      Settlement oracle f warm (.run r rollback) sub.result.visible (sub.result.world f.world)
        (sub.result.journal rollback) sub.left sub.ledger.events

/-- The tail is exactly the child followed by the resumed caller.
The reserve stays with the parent throughout the child. -/
def Joined (oracle : Oracle fork) (w : World) (d : Nat) (f : Frame) (sub : Subcall)
    (warm : Journal) (entry : Entry n fork) (held : Nat) (out : Answer g (active f)) : Prop :=
  ∃ o u j' left, ∃ bill : Ledger n left 0,
    Settlement oracle f warm entry o u j' left bill.events ∧
    Suffix oracle w d j' (sub.resume o u) (held + left) out bill.events

private theorem joined {k : Smaller g} (same : ∀ b lt, k b lt = run oracle w (b + 1) b (Nat.lt_succ_self b))
    (p : Paid g w j f fork) (sub : Subcall) (eq : step f limits fork.isa.decode fork.isa.plan = .call sub)
    {out : Answer g (active f)} (done : Move.finish k d (invoke oracle k d p sub eq) = .ok out) :
    let s := splitGas g p.own p.terms.action (p.within p.affordable).1
    Joined oracle w d f sub p.terms.journal
      (enter s.grant w d f p.terms.journal p.terms.action sub fork) s.held out := by
  unfold invoke at done
  dsimp only at done ⊢
  split at done
  all_goals rename_i entry; rw [entry]
  all_goals simp only [bind, Except.bind, pure, Except.pure] at done
  all_goals try simp only [Move.finish.eq_3, Except.map] at done
  all_goals split at done <;> try contradiction
  · rename_i tail
    rw [same] at tail
    cases done
    exact ⟨_, _, _, _, Ledger.empty _ _, .refused, suffix_of_run tail rfl rfl⟩
  · rename_i tail
    rw [same] at tail
    cases done
    exact ⟨_, _, _, _, Ledger.fee (Nat.zero_le _), .collision _, suffix_of_run tail rfl rfl⟩
  · rename_i r _ _ result resolved
    have paid := child same (original_eq entry) resolved
    simp only [Move.finish, Except.map] at done
    split at done
    · contradiction
    rename_i tail
    rw [same] at tail
    cases done
    exact ⟨_, _, _, _, (if r.msg.codeAddress.isNone then result.deposit fork else result).ledger,
      .completed paid, suffix_of_run tail rfl rfl⟩

/-- The EIP-150 cap and stipend determine the exact budget of
the child in the trace. Gas returned by that child is added to the
reserve before the caller's next instruction. -/
theorem invocation (less : g < n) (h : Height f) {out : Answer g (active f)}
    (done : run oracle w n g less d j f h = .ok out)
    (accepted : Admitted fork w j f g) {sub : Subcall} (after : step f limits fork.isa.decode fork.isa.plan = .call sub) :
    let sent := grant fork f (g - fork.spec.debit w j f)
    let reserve := g - localDebit fork w j f - sent
    ∃ warm, Accesses fork.spec w j f warm ∧
      Joined oracle w d f sub warm (enter sent w d f warm (fork.spec.action f) sub fork) reserve out := by
  have ready := (fork.arguments f).mpr accepted.1
  let q := quote w j f ready
  have ok := fork.instruction q h
  have yes := (ok.admission g).mpr accepted.2.1
  let s := splitGas g q.own q.terms.action (q.within yes).1
  obtain ⟨sent, paid⟩ := forwarding fork q h s
  have held : g - q.own - s.grant = s.held := by omega
  dsimp only
  refine ⟨q.terms.journal, ok.journal, ?_⟩
  rw [← sent, ← ok.action, ← local_cost fork q h, held]
  cases n with
  | zero => omega
  | succ n =>
    rw [run] at done
    change (quote w j f ready).required ≤ g at yes
    unfold tick advance at done
    simp only [dite_eq_left ready, dite_eq_left yes] at done
    split at done <;> rename_i _ eq <;> rw [after] at eq <;> cases eq
    let k : Smaller g := fun b lt =>
      run oracle w n b (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ less))
    have same (b : Nat) (lt : b < g) : k b lt = run oracle w (b + 1) b (Nat.lt_succ_self b) :=
      run_unique oracle w n _ (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ less)) _
    exact joined (oracle := oracle) (k := k) (d := d) same ⟨q, h, yes⟩ sub after done

end Omegyu.Evm.Fork
