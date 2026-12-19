import Omegyu.Compile.Law.Sound.Installed
import Omegyu.Evm.Resource.Budget
import Omegyu.Evm.Resource.Stack.Input

/-!
# Resource contracts for public entrypoints

A resource plan covers installed signatures, the receiver and every
dispatch refusal. The limits concern metered execution
on the complete image, including every possible constructor result.
-/

namespace Omegyu

open Evm.Gas (Budget)

namespace Resources

/-- Identify methods by their typed signatures. Empty calldata is a
distinct route even when a method happens to have selector zero. -/
inductive Route where
  | method (sig : Sig)
  | receive
  | short (includeEmpty : Bool)
  | unknown (installed : List U256)
  | within (route : Route) (word : Evm.Gas.Stack.Window)
  deriving Repr, DecidableEq

def Route.Selects : Route → ByteArray → Prop
  | .method sig, data =>
    4 ≤ (BitVec.ofNat 256 data.size).toNat ∧
      U256.ofBytes (data.extract 0 4) = selector sig.name sig.params
  | .receive, data => data.size = 0
  | .short includeEmpty, data => data.size < 4 ∧ (data.size = 0 → includeEmpty)
  | .unknown installed, data =>
    4 ≤ (BitVec.ofNat 256 data.size).toNat ∧ U256.ofBytes (data.extract 0 4) ∉ installed
  | .within route word, data => route.Selects data ∧ word.Accepts data

/-- Restrict a report to a word at a byte offset, counting the selector.
These conditional routes cannot discharge an unrestricted declaration. -/
def Route.wordAtMost (route : Route) (offset bound : U256) : Route :=
  .within route ⟨offset, 0, bound, by rw [BitVec.le_def]; exact Nat.zero_le _⟩

def Route.wordEq (route : Route) (offset value : U256) : Route :=
  .within route ⟨offset, value, value, by rw [BitVec.le_def]; exact Nat.le_refl _⟩

theorem Route.wordAtMost_iff {route : Route} {offset bound : U256} {data : ByteArray} :
    (route.wordAtMost offset bound).Selects data ↔
      route.Selects data ∧ Evm.Gas.Stack.load data offset ≤ bound := by
  simp [wordAtMost, Selects, Evm.Gas.Stack.Window.Accepts, BitVec.le_def]

theorem Route.wordEq_iff {route : Route} {offset value : U256} {data : ByteArray} :
    (route.wordEq offset value).Selects data ↔
      route.Selects data ∧ Evm.Gas.Stack.load data offset = value := by
  simp only [wordEq, Selects, Evm.Gas.Stack.Window.Accepts, BitVec.le_def]
  constructor
  · exact fun ⟨h, lo, hi⟩ => ⟨h, BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)⟩
  · rintro ⟨h, eq⟩
    rw [eq]
    exact ⟨h, Nat.le_refl _, Nat.le_refl _⟩

/-- On representable calldata the dispatcher sees the actual length. -/
theorem Route.method_iff {sig : Sig} {data : ByteArray} (fits : data.size < 2^256) :
    (Route.method sig).Selects data ↔
      4 ≤ data.size ∧ U256.ofBytes (data.extract 0 4) = selector sig.name sig.params := by
  simp only [Selects, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

def routes (c : Contract) : List Route :=
  c.methods.map (fun m => .method m.sig) ++ c.receive.toList.map (fun _ => .receive) ++
    [.short c.receive.isNone, .unknown (c.methods.map Method.selector)]

/-- The same selector lookup as the wire dispatcher. Keeping refusal
routes separate prevents an unbounded method from hiding a cheap refusal. -/
def classify (c : Contract) (data : ByteArray) : Route :=
  if data.size < 4 then
    if data.size = 0 ∧ c.receive.isSome then .receive else .short c.receive.isNone
  else match c.route (U256.ofBytes (data.extract 0 4)) with
    | some m => .method m.sig
    | none => .unknown (c.methods.map Method.selector)

theorem classify_mem (c : Contract) (data : ByteArray) : classify c data ∈ routes c := by
  unfold classify
  split
  · cases r : c.receive <;> simp [routes, r] <;> split <;> simp_all
  split
  · rename_i m hit
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun m : Method c.immutables => Route.method m.sig)
        (List.mem_of_find?_eq_some hit)))
  · simp [routes]

theorem classify_selects (c : Contract) {data : ByteArray} (fits : data.size < 2^256) :
    (classify c data).Selects data := by
  unfold classify
  split
  · rename_i short
    split
    · exact (by assumption : data.size = 0 ∧ c.receive.isSome).1
    · exact ⟨short, by cases r : c.receive <;> simp_all⟩
  · have length : 4 ≤ (BitVec.ofNat 256 data.size).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
      omega
    split
    · rename_i m hit
      unfold Contract.route at hit
      have eq := List.find?_some hit
      exact ⟨length, (beq_iff_eq.mp eq).symm⟩
    · rename_i miss
      refine ⟨length, ?_⟩
      intro h
      obtain ⟨m, mem, eq⟩ := List.mem_map.mp h
      exact List.find?_eq_none.mp miss m mem (beq_iff_eq.mpr eq)

def Route.refused : Route → Bool
  | .short _ | .unknown _ => true
  | _ => false

theorem classify_refused {c : Contract} {data : ByteArray}
    (rejected : (classify c data).refused) (ctx : Context) (s : State) :
    c.call ctx data s = .error .refused := by
  unfold classify at rejected
  by_cases empty : data.size = 0
  · cases r : c.receive <;> simp [empty, r, Route.refused] at rejected
    simp [Contract.call, Contract.dispatch, Contract.accept, empty, r]
    rfl
  by_cases short : data.size < 4
  · simp [Contract.call, Contract.dispatch, empty, short]; rfl
  cases hit : c.route (U256.ofBytes (data.extract 0 4)) with
  | some => simp [short, hit, Route.refused] at rejected
  | none => simp [Contract.call, Contract.dispatch, empty, short, hit]; rfl

structure Rule where
  route : Route
  budget : Budget
  deriving Repr, DecidableEq

def Rule.method (sig : Sig) (budget : Budget) : Rule := ⟨.method sig, budget⟩
def Rule.receive (budget : Budget) : Rule := ⟨.receive, budget⟩

def Complete (c : Contract) (rules : List Rule) : Prop :=
  (rules.map Rule.route).Nodup ∧ (rules.map Rule.route).Perm (routes c)

/-- A conditional report cannot replace a bound for an installed route. -/
theorem Complete.unrestricted {c : Contract} {rules : List Rule} (valid : Complete c rules)
    (route : Route) (w : Evm.Gas.Stack.Window) : .within route w ∉ rules.map Rule.route := by
  rw [valid.2.mem_iff]
  simp [routes]

instance (c : Contract) (rules : List Rule) : Decidable (Complete c rules) := by
  unfold Complete
  infer_instance

end Resources

open Resources

/-- The author declares limits once per public entrypoint. The proof
checks the inventory, without making any claim yet about the costs. -/
structure Contract.ResourcePlan (c : Contract) where
  rules : List Rule
  complete : Complete c rules := by first | decide +kernel | decide

namespace Contract.ResourcePlan

variable {c : Contract}

def check (c : Contract) (rules : List Rule) : Option c.ResourcePlan :=
  if h : Complete c rules then some ⟨rules, h⟩ else none

theorem covers (plan : c.ResourcePlan) (key : Route) :
    key ∈ routes c ↔ ∃ r ∈ plan.rules, r.route = key := by
  rw [← plan.complete.2.mem_iff, List.mem_map]

/-- Total dispatch for computed calldata. The proof of membership
comes from completeness, including on a refused request. -/
def ruleFor (plan : c.ResourcePlan) (data : ByteArray) :
    {r : Rule // r ∈ plan.rules ∧ r.route = classify c data} :=
  match hit : plan.rules.find? (fun r : Rule => decide (r.route = classify c data)) with
  | some r => ⟨r, List.mem_of_find?_eq_some hit, by simpa using List.find?_some hit⟩
  | none => False.elim (by
    obtain ⟨r, mem, eq⟩ := (plan.covers _).mp (classify_mem c data)
    exact List.find?_eq_none.mp hit r mem (decide_eq_true eq))

theorem selected (plan : c.ResourcePlan) {data : ByteArray} (fits : data.size < 2^256) :
    (plan.ruleFor data).val.route.Selects data := by
  rw [(plan.ruleFor data).property.2]
  exact classify_selects c fits

theorem unique (plan : c.ResourcePlan) {x y : Rule} (left : x ∈ plan.rules)
    (right : y ∈ plan.rules) (same : x.route = y.route) : x = y := by
  have noDup := plan.complete.1
  generalize plan.rules = rules at *
  induction rules with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp noDup
    rcases List.mem_cons.mp left with rfl | l <;> rcases List.mem_cons.mp right with rfl | r
    · rfl
    · exact False.elim (fresh (List.mem_map.mpr ⟨_, r, same.symm⟩))
    · exact False.elim (fresh (List.mem_map.mpr ⟨_, l, same⟩))
    · exact ih l r tail

end Contract.ResourcePlan

/-- World on entry to an ordinary message transaction. The sender
has prepaid and spent its nonce. A billed call proves the transfer
succeeds, even when the frame subsequently reverts. -/
def Evm.Gas.Receipt.entered {fork : Evm.Fork} {t : Evm.Gas.Envelope}
    (r : Evm.Gas.Receipt t fork) : Evm.World :=
  (r.rollback.transfer t.sender r.target t.value).getD r.rollback

namespace Compile

open Evm (Frame Fork Block Message)
open Evm.Gas

variable {backend : Target} {c : Contract} {program : Compiled backend}

/-- Prove this for each rule, for a chosen external interpreter. Includes
malformed arguments with this selector, insufficient gas and reverts.
There is no restriction on initial storage, balances or access sets. -/
def Ensures (c : Contract) (program : Compiled backend) (route : Route)
    (oracle : Evm.Gas.Oracle backend.fork) (post : Nat → History → Bool → Prop) : Prop :=
  ∀ (v : c.ctorResult.denote) (b : Block) (msg : Message) (world original : Evm.World)
    (j : Journal) (g d : Nat),
    msg.code = program.runtime ++ wordBytes (c.ctorResult.encode v) →
    msg.static = false → route.Selects msg.data →
    let f := Frame.enter b msg world backend.fork.isa.decode
    ∀ out : Answer g (active f),
      run oracle original (g + 1) g (Nat.lt_succ_self _) d j f (Nat.zero_le _) = .ok out →
        post d out.ledger.events (Fork.failed out.result)

def Bounded (c : Contract) (program : Compiled backend) (rule : Rule)
    (oracle : Evm.Gas.Oracle backend.fork) : Prop :=
  Ensures c program rule.route oracle fun d events _ => rule.budget.Holds d events

def Verified (plan : c.ResourcePlan) (program : Compiled backend) (oracle : Evm.Gas.Oracle backend.fork) : Prop :=
  ∀ rule ∈ plan.rules, Bounded c program rule oracle

variable {oracle : Evm.Gas.Oracle backend.fork} {t : Envelope} {b : Block} {world : Evm.World}
  {addr : Address} {words : List U256} {receipt : Receipt t backend.fork}

/-- Recover the frame and its exit from a transaction, with the exact
initial payment, journal and code at the installed address. -/
theorem Installed.frame (installed : Installed c program addr words world)
    (sent : t.to = some addr) (ordinary : addr ∉ backend.fork.system.precompiles)
    (billed : transact oracle t b world = .ok receipt) :
    let msg := t.message addr (program.runtime ++ wordBytes words)
    let f := Frame.enter b msg receipt.entered backend.fork.isa.decode
    receipt.rollback.transfer t.sender addr t.value = some receipt.entered ∧
    ∃ actual : Answer (t.budget backend.fork) (active f),
      run oracle world (t.budget backend.fork + 1) _ (Nat.lt_succ_self _) 0
        (t.warm b world addr backend.fork) f (Nat.zero_le _) = .ok actual ∧
      actual.ledger.events = receipt.events ∧
      (⟨actual.left, actual.result⟩ : (l : Nat) × Exit l) =
        ⟨receipt.answer.left, receipt.answer.result⟩ := by
  have tx := Fork.conformance billed
  rcases tx.origin with ⟨none, _⟩ | ⟨req, init, src⟩
  · rw [sent] at none; contradiction
  have dest := init.destination.trans sent
  have code : req.msg.code = program.runtime ++ wordBytes words := by
    have ordinary := program.ordinary (wordBytes words)
    have loaded := installed.account.code
    have nonempty : (world.account addr).code.size ≠ 0 := by
      rw [loaded, ByteArray.size_append]
      have := program.nonempty
      omega
    have protect := t.protected_account b world addr backend.fork nonempty (by rwa [loaded])
    have executable := Evm.World.executable_eq (protect.1.trans loaded) ordinary
    simpa only [init.code, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Envelope.target, sent]
      using executable
  have data : req.msg.data = t.data := by simp [init.data, sent]
  have nonempty : req.msg.code.size ≠ 0 := by
    rw [code, ByteArray.size_append]
    have := program.nonempty
    omega
  have native : req.native = false := by simp [Evm.Gas.Request.native, dest, ordinary]
  unfold Fork.Source at src
  rw [ite_eq_right (by simp [native])] at src
  obtain ⟨body, eq, exec⟩ := src
  rw [ite_eq_right nonempty] at exec
  obtain ⟨actual, run, trace, result⟩ := exec
  have target : t.target world = addr := by simp [Envelope.target, sent]
  have payment := init.payment (by simp [sent])
  rw [target] at payment
  have entry : receipt.entered = req.world := by
    simp only [Receipt.entered, tx.target, target, payment, Option.getD_some]
  have message : req.msg = t.message addr (program.runtime ++ wordBytes words) := by
    obtain ⟨caller, origin, txn, value, writable⟩ := init.context
    have self := init.target.trans target
    change Message.mk req.msg.self req.msg.code req.msg.codeAddress req.msg.caller
      req.msg.origin req.msg.tx req.msg.value req.msg.data req.msg.static = _
    simp only [Envelope.message, self, code, dest, caller, origin, txn, value, data, writable,
      sent, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  have journal := init.journal
  rw [target] at journal
  dsimp only
  rw [init.depth, init.snapshot, journal] at run
  rw [entry, ← message, ← init.block]
  rw [← init.block] at run
  unfold Receipt.events
  rw [eq, ite_eq_right (by simp [dest])]
  exact ⟨payment, actual, run, trace, result⟩

theorem Installed.ensures (installed : Installed c program addr words world)
    (sent : t.to = some addr) (ordinary : addr ∉ backend.fork.system.precompiles)
    (billed : transact oracle t b world = .ok receipt) {route : Route}
    (selected : route.Selects t.data) {post : Nat → History → Bool → Prop}
    (proof : Ensures c program route oracle post) :
    post 0 receipt.events (Fork.failed receipt.answer.result) := by
  obtain ⟨v, rfl⟩ := installed.typed
  obtain ⟨_, actual, run, trace, result⟩ := installed.frame sent ordinary billed
  have costs := proof v b (t.message addr _) receipt.entered world (t.warm b world addr backend.fork) _ 0
    (by simp [Envelope.message, sent]) rfl (by simpa [Envelope.message, sent] using selected)
    actual run
  have same := congrArg (fun x : (n : Nat) × Exit n => Fork.failed x.2) result
  change Fork.failed actual.result = Fork.failed receipt.answer.result at same
  rwa [trace, same] at costs

theorem Installed.budget (installed : Installed c program addr words world)
    (sent : t.to = some addr) (ordinary : addr ∉ backend.fork.system.precompiles)
    (billed : transact oracle t b world = .ok receipt) {plan : c.ResourcePlan}
    (verified : Verified plan program oracle) {rule : Rule} (listed : rule ∈ plan.rules)
    (selected : rule.route.Selects t.data) :
    receipt.gasUsed ≤ receipt.ceiling rule.budget ∧
      receipt.own.memory ≤ rule.budget.memory ∧ receipt.own.stack ≤ rule.budget.stack :=
  receipt.budget (installed.ensures sent ordinary billed selected (verified rule listed))

end Compile

end Omegyu
