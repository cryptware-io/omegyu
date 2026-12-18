import Omegyu.Evm.Gas.Frame.Law

/-!
# The cost of an actual metered step

An unsuccessful admission or instruction fault burns the frame's
balance. Otherwise the first event charges the exact local share
of the fork's debit. Children own their grant, including any stipend.
-/

namespace Omegyu.Evm.Fork

open Gas

variable {fork : Fork} {w : World} {j : Journal} {f : Frame} {g d : Nat}
  {oracle : Oracle fork} {k : Smaller g} {out : Answer g (active f)}

/-- A rejected price burns the whole budget before any child or
storage effect, including an SSTORE below the sentry. -/
theorem out_of_gas (oracle : Oracle fork) {g : Nat} (run : Smaller g) (d : Nat)
    (h : Height f) (ready : Ready f fork.isa) (no : ¬fork.spec.affordable w j f g) :
    tick oracle w g run d j f h = .ok (abort g d h .outOfGas) :=
  short_budget _ _ _ h ready (Nat.lt_of_not_ge fun ok =>
    no (((fork.instruction (quote w j f ready) h).admission _).mp ok))

private theorem invoked (p : Paid g w j f fork) (sub : Subcall) (stepEq : step f limits fork.isa.decode fork.isa.plan = .call sub)
    (done : Move.finish k d (invoke oracle k d p sub stepEq) = .ok out) :
    out.ledger.events.head? =
      some (.instruction d f.pc f.stack.length (fork.spec.memory f) p.own) := by
  have same := (fork.instruction p.toQuote p.height).memory
  rw [← fork.rules.checked.semantics, stepEq] at same
  change ∀ o u, active (sub.resume o u) = _ at same
  unfold invoke at done
  dsimp only at done
  split at done
  all_goals simp only [bind, Except.bind, pure, Except.pure] at done
  all_goals try split at done
  all_goals simp only [Move.finish, Except.map] at done
  all_goals try contradiction
  all_goals split at done <;> first | contradiction | cases done
  all_goals simp only [Charge.joinChild, Charge.apply, Paid.charge, Ledger.record, List.head?_cons, same]

/-- The normal charge is defined even if the subsequent child
or a later instruction fails. -/
def localDebit (fork : Fork) (w : World) (j : Journal) (f : Frame) : Nat :=
  fork.spec.debit w j f - match fork.spec.action f with
    | .call _ true => 2300
    | _ => 0

def fault (fork : Fork) (f : Frame) : Step → Bool
  | .next _ | .call _ => false
  | .halt result =>
    match fork.spec.action f with
    | .destroy _ => f.msg.static
    | _ => match result with
      | .failed _ => true
      | _ => false

def failed : Exit n → Bool
  | .failed _ => true
  | _ => false

def Burned (f : Frame) (d : Nat) (out : Answer g (active f)) : Prop :=
  out.left = 0 ∧ failed out.result = true ∧
  out.ledger.events = [.instruction d f.pc f.stack.length ((f.memory.bytes.size + 31) / 32) g]

def Recorded (fork : Fork) (w : World) (j : Journal) (f : Frame) (d : Nat)
    (out : Answer g (active f)) : Prop :=
  out.ledger.events.head? =
    some (.instruction d f.pc f.stack.length (fork.spec.memory f) (localDebit fork w j f))

theorem local_cost (fork : Fork) (q : Quote w j f fork.isa) (h : Height f) : q.own = localDebit fork w j f := by
  have ok := fork.instruction q h
  unfold localDebit
  rw [← ok.charge, ← ok.action, Quote.upfront]
  cases q.terms.action with
  | call _ value => cases value <;> simp [Action.stipend]
  | _ => simp [Action.stipend]

private theorem stopped (p : Paid g w j f fork) (o : Outcome) :
    if fault fork f (.halt o) then Burned f d (p.halt d o) else Recorded fork w j f d (p.halt d o) := by
  have ok := fork.instruction p.toQuote p.height
  unfold fault Paid.halt
  rw [← ok.action]
  cases act : p.terms.action with
  | destroy target =>
    cases f.msg.static <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [Recorded, Paid.stop, Ledger.record, List.head?_cons, ok.allocation,
        local_cost fork p.toQuote p.height]
    · exact ⟨rfl, rfl, rfl⟩
  | _ =>
    cases o <;> first
      | exact ⟨rfl, rfl, rfl⟩
      | simp only [Bool.false_eq_true, ↓reduceIte, Recorded, Paid.stop, Ledger.record,
          List.head?_cons, ok.allocation, local_cost fork p.toQuote p.height]

private theorem paid_step (h : Height f) (ready : Ready f fork.isa)
    (afford : fork.spec.affordable w j f g) (done : tick oracle w g k d j f h = .ok out) :
    if fault fork f (step f limits fork.isa.decode fork.isa.plan) then Burned f d out else Recorded fork w j f d out := by
  let q := quote w j f ready
  have ok := fork.instruction q h
  have yes := (ok.admission g).mpr afford
  change (quote w j f ready).required ≤ g at yes
  unfold tick advance at done
  simp only [dite_eq_left ready, dite_eq_left yes] at done
  split at done
  · rename_i o after
    rw [after]
    cases done
    exact stopped _ _
  · rename_i next after
    have same := ok.memory
    rw [← fork.rules.checked.semantics] at same
    rw [after] at same ⊢
    change active next = _ at same
    simp only [pure, Except.pure, Move.finish, Except.map] at done
    split at done
    · contradiction
    cases done
    simp only [fault, Bool.false_eq_true, ↓reduceIte, Recorded, Charge.apply, Paid.charge, Ledger.record,
      List.head?_cons, observe_active, same, local_cost fork (quote w j f ready) h]
  · rename_i sub after
    have eq := invoked _ _ after done
    rw [after]
    rw [local_cost fork (quote w j f ready) h] at eq
    exact eq

def Admitted (fork : Fork) (w : World) (j : Journal) (f : Frame) (g : Nat) : Prop :=
  (fork.spec.format f).2.2.1 ≤ f.stack.length ∧ fork.spec.affordable w j f g ∧ fault fork f (step f limits fork.isa.decode fork.isa.plan) = false

/-- The first event of any completed suffix is determined by the
input frame alone. This includes failed calls, reverted children,
creation collisions and failures further down the trace. -/
theorem execution {n : Nat} (less : g < n) (h : Height f)
    (done : run oracle w n g less d j f h = .ok out) :
    (Admitted fork w j f g ∧ Recorded fork w j f d out) ∨
    (¬Admitted fork w j f g ∧ Burned f d out) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [run] at done
    unfold Admitted
    rw [← fork.arguments]
    by_cases ready : Ready f fork.isa
    · by_cases affordable : fork.spec.affordable w j f g
      · have check := paid_step h ready affordable done
        cases err : fault fork f (step f limits fork.isa.decode fork.isa.plan) with
        | false => exact .inl ⟨⟨ready, affordable, rfl⟩, by simpa [err] using check⟩
        | true => exact .inr ⟨by simp, by simpa [err] using check⟩
      · rw [out_of_gas _ _ _ h ready affordable] at done
        cases done
        exact .inr ⟨fun valid => affordable valid.2.1, rfl, rfl, rfl⟩
    · rw [underflow _ _ _ h (Nat.lt_of_not_ge ready)] at done
      cases done
      exact .inr ⟨fun valid => ready valid.1, rfl, rfl, rfl⟩

/-- The tail is an execution at the new budget with the same exit.
Both traces include all nested calls still to come. -/
def Suffix (oracle : Oracle fork) (w : World) (d : Nat) (j : Journal) (t : Frame) (budget : Nat)
    (out : Answer g n) (prior : History := []) : Prop :=
  ∃ ht : Height t, ∃ rest : Answer budget (active t),
    run oracle w (budget + 1) budget (Nat.lt_succ_self _) d j t ht = .ok rest ∧
    out.ledger.events.tail = prior ++ rest.ledger.events ∧
    (⟨rest.left, rest.result⟩ : (l : Nat) × Exit l) = ⟨out.left, out.result⟩

theorem suffix_of_run {m : Nat} {t : Frame} {budget n : Nat} {ht : Height t}
    {less : budget < m} {rest : Answer budget (active t)}
    (tail : run oracle w m budget less d j t ht = .ok rest)
    {whole : Answer g n} {prior : History}
    (events : whole.ledger.events.tail = prior ++ rest.ledger.events)
    (same : (⟨rest.left, rest.result⟩ : (l : Nat) × Exit l) = ⟨whole.left, whole.result⟩) :
    Suffix oracle w d j t budget whole prior := by
  refine ⟨ht, rest, ?_, events, same⟩
  rw [run_unique oracle w _ m _ less]
  exact tail

/-- For any ordinary successor the machine actually continues with
the specified access sets, credit, remaining gas and resource sizes.
The observed residual replaces the placeholder on GAS. -/
theorem transition {n : Nat} (less : g < n) (h : Height f)
    (done : run oracle w n g less d j f h = .ok out)
    (accepted : Admitted fork w j f g) {t : Frame} (after : step f limits fork.isa.decode fork.isa.plan = .next t) :
    let budget := g - localDebit fork w j f
    let next := observe (opcode f fork.isa) budget t
    next.stack.length = fork.spec.height f ∧ active next = fork.spec.memory f ∧
      ∃ j', Accesses fork.spec w j f j' ∧
        Suffix oracle w d j' next budget out := by
  have ready := (fork.arguments f).mpr accepted.1
  have ok := fork.instruction (quote w j f ready) h
  have size := ok.memory
  have items := ok.stack
  rw [← fork.rules.checked.semantics, after] at size items
  have yes := (ok.admission g).mpr accepted.2.1
  dsimp only
  rw [← local_cost fork (quote w j f ready) h, observe_active]
  refine ⟨?_, size, (quote w j f ready).terms.journal, ok.journal, ?_⟩
  · unfold observe
    split <;> simpa using (show t.stack.length = fork.spec.height f from items)
  cases n with
  | zero => omega
  | succ n =>
    rw [run] at done
    unfold tick advance at done
    simp only [dite_eq_left ready, dite_eq_left yes] at done
    split at done <;> rename_i _ eq <;> rw [after] at eq <;> cases eq
    simp only [pure, Except.pure, Move.finish, Except.map] at done
    split at done
    · contradiction
    rename_i rest tail
    cases done
    exact suffix_of_run tail rfl rfl

/-- Balances are settled immediately. Code, nonce and storage survive
until transaction finalization, even for a newly created account.
Only a self-transfer on a deletion-eligible account burns funds. -/
def Destruct (fork : Fork) (before : World) (warm : Journal)
    (self target : Address) (after : World) : Prop :=
  after.logs = before.logs ∧ after.transient = before.transient ∧
  ∀ a, let old := before.account a
    after.account a =
      if a = self then
        if self = target ∧ ¬fork.system.deletes warm self then old
        else { old with balance := 0 }
      else if a = target then { old with balance := old.balance + (before.account self).balance }
      else old

theorem destroy_effect (fork : Fork) (w : World) (j : Journal) (self target : Address) :
    Destruct fork w j self target (destroy w j self target fork).1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold destroy; dsimp only; split <;> rfl
  · unfold destroy; dsimp only; split <;> rfl
  intro a
  by_cases same : self = target <;> by_cases owner : a = self <;>
    by_cases receiver : a = target <;> cases fresh : fork.system.deletes j self <;>
    simp_all [destroy, World.credit, World.account, Std.TreeMap.getD_insert,
      Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm]

/-- Reverts expose no journal. SELFDESTRUCT has a separate effect
in the metered machine and keeps the final refund counter. -/
def Closed (fork : Fork) (f : Frame) (o : Outcome) (warm : Journal) (result : Exit n) : Prop :=
  match fork.spec.action f with
  | .destroy target =>
    ∃ w j, result = .returned .empty w j ∧ Destruct fork f.world warm f.msg.self target w ∧
      j.created = warm.created ∧ j.refund = warm.refund ∧
      j.accounts = warm.accounts ∧ j.slots = warm.slots ∧
      ∀ a, a ∈ j.deletions ↔ a ∈ warm.deletions ∨ a = f.msg.self ∧ fork.system.deletes warm a
  | _ => match o with
    | .returned bytes => result = .returned bytes f.world warm
    | .reverted bytes => result = .reverted bytes
    | .failed _ => False

private theorem closed (p : Paid g w j f fork) (o : Outcome) (accepted : fault fork f (.halt o) = false) :
    let out := p.halt d o
    out.left = g - p.own ∧ out.ledger.events.tail = [] ∧ Closed fork f o p.terms.journal out.result := by
  have ok := fork.instruction p.toQuote p.height
  unfold Closed Paid.halt
  unfold fault at accepted
  rw [← ok.action] at accepted ⊢
  cases act : p.terms.action with
  | destroy target =>
    rw [act] at accepted
    change f.msg.static = false at accepted
    dsimp only
    rw [ite_eq_right (by simp [accepted] : ¬f.msg.static = true)]
    refine ⟨rfl, rfl, _, _, rfl, destroy_effect _ _ _ _ _, ?_⟩
    simp only [destroy]
    split <;> simp <;> grind
  | _ => cases o <;> first | exact ⟨rfl, rfl, rfl⟩ | simp [act] at accepted

/-- A successful halt or REVERT settles at the exact remaining gas.
It contributes just one event, with no hidden charge. -/
theorem termination {n : Nat} (less : g < n) (h : Height f)
    (done : run oracle w n g less d j f h = .ok out)
    (accepted : Admitted fork w j f g) {o : Outcome} (after : step f limits fork.isa.decode fork.isa.plan = .halt o) :
    out.left = g - localDebit fork w j f ∧ out.ledger.events.tail = [] ∧
      ∃ warm, Accesses fork.spec w j f warm ∧ Closed fork f o warm out.result := by
  have ready := (fork.arguments f).mpr accepted.1
  let q := quote w j f ready
  have ok := fork.instruction q h
  have yes := (ok.admission g).mpr accepted.2.1
  have no := accepted.2.2
  rw [after] at no
  cases n with
  | zero => omega
  | succ n =>
    rw [run] at done
    change (quote w j f ready).required ≤ g at yes
    unfold tick advance at done
    simp only [dite_eq_left ready, dite_eq_left yes] at done
    split at done <;> rename_i _ eq <;> rw [after] at eq <;> cases eq
    cases done
    have fin := closed (d := d) (⟨q, h, yes⟩ : Paid g w j f fork) o no
    rw [← local_cost fork q h]
    exact ⟨fin.1, fin.2.1, _, ok.journal, fin.2.2⟩

end Omegyu.Evm.Fork
