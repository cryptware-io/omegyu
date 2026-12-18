import Omegyu.Evm.Fork.Conformance
import Omegyu.Evm.Prague.Fork

/-!
# From a Prague receipt to a derivation of the entire local execution

The rules describe finite executions by their frame effects, journals,
gas, ledger and results. They include every locally executed child and
every resumed caller. An oracle answer is an explicit leaf of the tree.
-/

namespace Omegyu.Evm.Prague

open Gas Fork

namespace Semantics

/-- SELFDESTRUCT is settled with the transaction journal. Its beneficiary
and immediate effects are specified by the request and Fork.Closed. -/
def terminal (f : Frame) (o : Outcome) : Outcome :=
  match request f with
  | .destroy _ => if f.msg.static then .failed .staticWrite else .returned .empty
  | _ => o

def metered (f : Frame) (gas : Nat) : Step :=
  match effect f gas (read f) with
  | .halt o => .halt (terminal f o)
  | other => other

private def observeStep (f : Frame) (gas : Nat) : Step → Step
  | .next t => .next (observe (opcode f) gas t)
  | .halt o => .halt (terminal f o)
  | .call sub => .call sub

theorem observed (f : Frame) (gas : Nat) :
    observeStep f gas (Evm.step f limits) = metered f gas := by
  rw [agreement, instruction]
  unfold metered observeStep
  rw [decode]
  generalize read f = op
  by_cases eg : op = .gas
  · subst op
    simp only [effect, push, next, fault]
    by_cases full : 1024 < f.stack.length + 1 <;> simp [observe, full]
  · have same : effect f referenceGas op = effect f gas op := by
      cases op <;> first | rfl | contradiction
    rw [same]
    cases effect f gas op <;> simp [observe, eg]

end Semantics

variable {oracle : Oracle .prague} {w : World} {j : Journal} {f : Frame} {d g n : Nat}
  {out : Answer g (active f)}

/-- The gas visible to GAS and available to the continuation before
deducting a child grant. -/
def residual (w : World) (j : Journal) (f : Frame) (g : Nat) : Nat :=
  g - localDebit .prague w j f

def result (w : World) (j : Journal) (f : Frame) (g : Nat) : Step :=
  Semantics.metered f (residual w j f g)

def Accepted (w : World) (j : Journal) (f : Frame) (g : Nat) : Prop :=
  (stack (byte f)).1 ≤ f.stack.length ∧ instructions.affordable w j f g ∧
    match result w j f g with
    | .halt (.failed _) => False
    | _ => True

theorem admitted : Admitted .prague w j f g ↔ Accepted w j f g := by
  unfold Admitted Accepted result
  rw [← Semantics.observed]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  change Fork.fault .prague f (step f limits) = false ↔ _
  cases step f limits with
  | next | call => simp [Fork.fault, Semantics.observeStep]
  | halt o =>
    simp only [Fork.fault, Semantics.observeStep, Semantics.terminal]
    change (match request f with
      | .destroy _ => f.msg.static
      | _ => match o with | .failed _ => true | _ => false) = false ↔ _
    cases request f <;> cases o <;> cases f.msg.static <;> simp

private theorem closed_terminal {o : Outcome} {warm : Journal} (x : Exit n)
    (ok : Closed .prague f o warm x) : Closed .prague f (Semantics.terminal f o) warm x := by
  simp only [Closed, Semantics.terminal, show Fork.prague.spec.action f = request f from rfl] at *
  cases eq : request f <;> rw [eq] at ok <;> exact ok

/-- Equality of all visible exit data, including unspent gas. -/
def Same {m k : Nat} (a : Answer g m) (b : Answer n k) : Prop :=
  (⟨a.left, a.result⟩ : (l : Nat) × Exit l) = ⟨b.left, b.result⟩

def depositIfCreate (r : Request g) (body : Answer g 0) : Answer g 0 :=
  if r.msg.codeAddress.isNone then body.deposit else body

def sent (w : World) (j : Journal) (f : Frame) (g : Nat) : Nat :=
  grant .prague f (g - debit w j f)

/-- Fault precedence in the model. A missing operand is detected before
billing. A funded instruction can still fail, for example on a static
write or a jump into the immediate of a PUSH. -/
inductive Rejected (w : World) (j : Journal) (f : Frame) (g : Nat) : Failure → Prop where
  | underflow (short : f.stack.length < (stack (byte f)).1) :
      Rejected w j f g (.instruction .stackUnderflow)
  | insufficient (enough : (stack (byte f)).1 ≤ f.stack.length)
      (short : ¬instructions.affordable w j f g) : Rejected w j f g .outOfGas
  | instruction {why : Fault} (enough : (stack (byte f)).1 ≤ f.stack.length)
      (paid : instructions.affordable w j f g) (failed : result w j f g = .halt (.failed why)) :
      Rejected w j f g (.instruction why)

private theorem halt_failure {o : Outcome} {why : Fault} (p : Paid g w j f .prague)
    (failed : Semantics.terminal f o = .failed why) :
    p.halt d o = abort g d p.height (.instruction why) := by
  have eq : p.terms.action = request f := (Fork.prague.instruction p.toQuote p.height).action
  unfold Semantics.terminal at failed
  unfold Paid.halt
  rw [eq]
  cases act : request f <;> rw [act] at failed
  case destroy =>
    cases st : f.msg.static <;> simp [st] at failed
    subst why
    rfl
  all_goals cases o <;> cases failed <;> rfl

private theorem rejection (h : Height f)
    (done : run oracle w (g + 1) g (Nat.lt_succ_self _) d j f h = .ok out)
    (bad : ¬Accepted w j f g) :
    ∃ why, Rejected w j f g why ∧ out = abort g d h why := by
  rw [run] at done
  by_cases ready : Ready f Fork.prague.isa
  case neg =>
    rw [underflow _ _ _ h (Nat.lt_of_not_ge ready)] at done
    exact ⟨_, .underflow (Nat.lt_of_not_ge (mt (arguments f).mpr ready)), (Except.ok.inj done).symm⟩
  have enough := (arguments f).mp ready
  by_cases affordable : instructions.affordable w j f g
  case neg =>
    rw [out_of_gas _ _ _ h ready affordable] at done
    exact ⟨_, .insufficient enough affordable, (Except.ok.inj done).symm⟩
  have yes := ((Fork.prague.instruction (quote w j f ready) h).admission g).mpr affordable
  have fails : ∃ why, result w j f g = .halt (.failed why) := by
    unfold Accepted at bad
    cases eq : result w j f g with
    | next | call => exact False.elim (bad ⟨enough, affordable, by rw [eq]; trivial⟩)
    | halt o =>
      cases o
      case failed why => exact ⟨why, rfl⟩
      all_goals exact False.elim (bad ⟨enough, affordable, by rw [eq]; trivial⟩)
  obtain ⟨why, failed⟩ := fails
  refine ⟨_, .instruction enough affordable failed, ?_⟩
  unfold result at failed
  rw [← Semantics.observed] at failed
  unfold tick advance at done
  simp only [dite_eq_left ready, dite_eq_left yes] at done
  split at done <;> rename_i _ eq <;> change step f limits = _ at eq <;> rw [eq] at failed
  · cases done
    exact halt_failure _ (Step.halt.inj failed)
  all_goals contradiction

mutual

/-- A finite derivation of a complete frame. Every nonterminal step
requires another derivation for the exact suffix of the ledger. -/
inductive Evaluates (oracle : Oracle .prague) :
    World → Nat → Journal → (f : Frame) → {g : Nat} → Answer g (active f) → Prop where
  | burn {w d j f g : _} {out : Answer g (active f)}
      {why : Failure} (reason : Rejected w j f g why) (burned : Burned f d out)
      (exit : (⟨out.left, out.result⟩ : (l : Nat) × Exit l) = ⟨0, .failed why⟩) :
      Evaluates @oracle w d j f out
  | halt {w d j f g o warm : _} {out : Answer g (active f)}
      (accepted : Accepted w j f g) (recorded : Recorded .prague w j f d out)
      (step : result w j f g = .halt o) (gas : out.left = residual w j f g)
      (last : out.ledger.events.tail = []) (access : Accesses instructions w j f warm)
      (closed : Closed .prague f o warm out.result) :
      Evaluates @oracle w d j f out
  | next {w d j f g warm t : _} {out : Answer g (active f)}
      {rest : Answer (residual w j f g) (active t)}
      (accepted : Accepted w j f g) (recorded : Recorded .prague w j f d out)
      (step : result w j f g = .next t) (height : t.stack.length = Prague.height f)
      (memory : active t = instructions.memory f) (access : Accesses instructions w j f warm)
      (tail : Evaluates @oracle w d warm t rest)
      (events : out.ledger.events.tail = rest.ledger.events) (exit : Same rest out) :
      Evaluates @oracle w d j f out
  | invoke {w d j f g warm o u j' left prior : _} {sub : Subcall} {out : Answer g (active f)}
      {rest : Answer (residual w j f g - sent w j f g + left) (active (sub.resume o u))}
      (accepted : Accepted w j f g) (recorded : Recorded .prague w j f d out)
      (step : result w j f g = .call sub) (access : Accesses instructions w j f warm)
      (child : Settles @oracle f warm
        (enter (sent w j f g) w d f warm (request f) sub) o u j' left prior)
      (tail : Evaluates @oracle w d j' (sub.resume o u) rest)
      (events : out.ledger.events.tail = prior ++ rest.ledger.events) (exit : Same rest out) :
      Evaluates @oracle w d j f out

/-- A child is refused, collides, receives an explicit foreign reply,
or supplies a complete derivation from its own code. -/
inductive Settles (oracle : Oracle .prague) :
    Frame → Journal → {g : Nat} → Entry g → Outcome → World → Journal → Nat → History → Prop where
  | refused {f warm g : _} :
      Settles @oracle f warm (.refused : Entry g) (.failed .callDepth) f.world warm g []
  | collision {f warm rollback : _} (g : Nat) :
      Settles @oracle f warm (.collision rollback : Entry g) (.reverted .empty) f.world rollback 0 [.fee g]
  | completed {f warm g rollback : _} {r : Request g} {sub : Answer g 0}
      (priced : Resolves @oracle false r sub) :
      Settles @oracle f warm (.run r rollback) sub.result.visible (sub.result.world f.world)
        (sub.result.journal rollback) sub.left sub.ledger.events

/-- Constructor code deposit is charged after local or foreign execution. -/
inductive Resolves (oracle : Oracle .prague) : Bool → {g : Nat} → Request g → Answer g 0 → Prop where
  | foreign {root : Bool} {g : Nat} {r : Request g} {reply : Reply g}
      (allowed : root = false ∨ r.native) (answered : oracle r = some reply) :
      Resolves @oracle root r (depositIfCreate r (reply.answer (r.msg.codeAddress.getD r.msg.self)))
  | empty {root : Bool} {g : Nat} {r : Request g} {body : Answer g 0}
      (allowed : root = true ∨ oracle r = none)
      (localCode : r.native = false) (empty : r.msg.code.size = 0)
      (same : body.left = g ∧ body.ledger.events = [] ∧ body.result = .returned .empty r.world r.journal) :
      Resolves @oracle root r (depositIfCreate r body)
  | code {root : Bool} {g : Nat} {r : Request g} {body : Answer g 0}
      {actual : Answer g (active (Frame.enter r.block r.msg r.world))}
      (allowed : root = true ∨ oracle r = none)
      (localCode : r.native = false) (nonempty : r.msg.code.size ≠ 0)
      (trace : Evaluates @oracle r.original r.depth r.journal (Frame.enter r.block r.msg r.world) actual)
      (events : actual.ledger.events = body.ledger.events) (exit : Same actual body) :
      Resolves @oracle root r (depositIfCreate r body)

end

private theorem deposit_length (r : Request g) (body : Answer g 0) :
    body.ledger.events.length ≤ (depositIfCreate r body).ledger.events.length := by
  have length (a b : Answer g 0) (p : Prop) [Decidable p] :
      (if p then a else b).ledger.events.length =
        if p then a.ledger.events.length else b.ledger.events.length := by
    by_cases h : p
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  obtain ⟨_, x, _⟩ := body
  cases x <;> simp [depositIfCreate, length, Answer.deposit, Ledger.finish]
  all_goals split <;> omega

/-- An induction hypothesis for all shorter executions, including
children which start with a different world, depth or budget. -/
private def Shorter (oracle : Oracle .prague) (limit : Nat) : Prop :=
  ∀ {w d j f g} {out : Answer g (active f)}, out.ledger.events.length < limit →
    ∀ {h : Height f}, run oracle w (g + 1) g (Nat.lt_succ_self _) d j f h = .ok out →
      Evaluates oracle w d j f out

private theorem resolution {root : Bool} {r : Request g} {a : Answer g 0}
    (source : Source oracle r a) (allowed : root = true ∨ oracle r = none)
    (ih : Shorter oracle n) (small : a.ledger.events.length < n) :
    Resolves oracle root r a := by
  unfold Source at source
  split at source
  · rename_i native
    obtain ⟨reply, provided, rfl⟩ := source
    have code : r.msg.codeAddress.isNone = false := by
      unfold Request.native at native
      cases h : r.msg.codeAddress <;> simp_all
    have foreign := Resolves.foreign (root := root) (.inr native) provided
    simpa [depositIfCreate, code] using foreign
  · rename_i ordinary
    have localCode := Bool.eq_false_iff.mpr ordinary
    obtain ⟨body, rfl, trace⟩ := source
    split at trace
    · exact .empty allowed localCode (by assumption) trace
    · obtain ⟨actual, ran, events, same⟩ := trace
      have lt : actual.ledger.events.length < n := by
        rw [events]
        exact Nat.lt_of_le_of_lt (deposit_length r body) small
      exact .code allowed localCode (by assumption) (ih lt ran) events same

private theorem settlement {warm : Journal} {e : Entry g} {o : Outcome}
    {u : World} {j' : Journal} {left : Nat} {prior : History}
    (child : Settlement oracle f warm e o u j' left prior)
    (ih : Shorter oracle n) (small : prior.length < n) :
    Settles oracle f warm e o u j' left prior := by
  cases child with
  | refused => exact .refused
  | collision => exact .collision _
  | @completed r rollback sub priced =>
    apply Settles.completed
    unfold Child at priced
    split at priced
    · exact resolution (source priced) (.inr (by assumption)) ih small
    · subst sub
      exact .foreign (.inl rfl) (by assumption)

private theorem smaller (recorded : Recorded .prague w j f d out) :
    out.ledger.events.tail.length < out.ledger.events.length := by
  unfold Recorded at recorded
  cases eq : out.ledger.events with
  | nil => rw [eq] at recorded; contradiction
  | cons => simp

private theorem derive (h : Height f)
    (done : run oracle w (g + 1) g (Nat.lt_succ_self _) d j f h = .ok out)
    (ih : Shorter oracle out.ledger.events.length) : Evaluates oracle w d j f out := by
  have lt := Nat.lt_succ_self g
  rcases Fork.execution lt h done with ⟨ok, record⟩ | ⟨reject, burn⟩
  case inr =>
    obtain ⟨why, reason, rfl⟩ := rejection h done (mt admitted.mpr reject)
    exact .burn reason burn rfl
  have accepted := admitted.mp ok
  have small := smaller record
  have eq : result w j f g = Semantics.observeStep f (residual w j f g) (step f limits) :=
    (Semantics.observed _ _).symm
  cases after : step f limits with
  | halt o =>
    rw [after] at eq
    obtain ⟨left, last, warm, access, final⟩ := termination lt h done ok after
    exact .halt accepted record eq left last access (closed_terminal _ final)
  | next t =>
    rw [after] at eq
    obtain ⟨height, mem, warm, access, ht, rest, tail, events, exit⟩ :=
      transition lt h done ok after
    rw [List.nil_append] at events
    rw [events] at small
    exact .next accepted record eq height mem access (ih small tail) events exit
  | call sub =>
    rw [after] at eq
    obtain ⟨warm, access, o, u, j', left, bill, child, ht, rest, tail, events, exit⟩ :=
      invocation lt h done ok after
    rw [events, List.length_append] at small
    have settled := settlement child ih (by omega)
    exact .invoke accepted record eq access settled (ih (by omega) tail) events exit

/-- Every completed local execution follows the instruction equations.
Induction on ledger length handles zero-priced halts, child grants and
refunded gas without assuming a fixed upper bound on control flow. -/
theorem execution (h : Height f)
    (done : run oracle w (g + 1) g (Nat.lt_succ_self _) d j f h = .ok out) :
    Evaluates oracle w d j f out := by
  suffices all : ∀ limit, Shorter oracle limit from
    all _ (Nat.lt_succ_self _) done
  intro limit
  induction limit with
  | zero => intro _ _ _ _ _ _ small; omega
  | succ n ih =>
    intro w d j f g out small h ran
    apply derive h ran
    intro w' d' j' f' g' rest shorter ht tail
    exact ih (Nat.lt_of_lt_of_le shorter (Nat.le_of_lt_succ small)) tail

theorem resolves {r : Request g} {a : Answer g 0} (source : Source oracle r a) :
    Resolves oracle true r a := by
  refine resolution source (.inl rfl) ?_ (Nat.lt_succ_self _)
  intro w d j f gas out _ h ran
  exact execution h ran

/-- A successful transaction evaluation includes reverted and exceptional
receipts. It either collides before entry or has a complete root derivation
along with the receipt's billing, resource and initialization laws. -/
theorem transaction {t : Envelope} {b : Block} {r : Receipt t .prague}
    (billed : transact oracle t b w = .ok r) :
    Conforms oracle t b w r ∧
    ((t.to = none ∧ (t.prepaid b w .prague).beginCreation t.sender (t.target w) t.value =
        .refused r.rollback ∧ r.answer.left = 0 ∧ failed r.answer.result ∧
        r.events = [.fee (t.budget .prague)]) ∨
      ∃ req, Initial t b w r.rollback req ∧ Resolves oracle true req r.answer) := by
  have ok := conformance billed
  refine ⟨ok, ?_⟩
  rcases ok.origin with collision | ⟨req, initial, body⟩
  · exact .inl collision
  · exact .inr ⟨req, initial, resolves body⟩

end Omegyu.Evm.Prague
