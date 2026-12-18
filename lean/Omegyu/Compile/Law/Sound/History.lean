import Omegyu.Compile.Law.Sound.Persistent

/-!
# One deployment followed by any finite sequence of funded calls

The hypotheses describe the transactions and the external environment.
The induction carries the representation, including on rollback. It ends
the lifetime at an actual account deletion.

With passing controls, clearing storage after a revert broke `advance`
and `Throughout.finish`. Replacing the sum of gas ceilings with zero
also broke `Throughout.finish`.
-/

namespace Omegyu.Compile

open Evm.Gas Resources

variable {c : Contract} {p : Compiled} {addr : Address} {w : Evm.World}
  {used : Slot.Footprint} {words : List U256} {storage : Loc → U256}
  {oracle : Evm.Gas.Oracle .prague} {replies : Stack.Replies oracle}
  {plan : c.ResourcePlan} {share : Bool} {fuel : Nat} {t : Envelope} {r : Receipt t}

def Retained (r : Receipt t) (addr : Address) : Prop :=
  addr ∉ (r.answer.result.journal {}).deletions

/-- Either the installed image survives with its state, or the address
is actually empty. Account deletion ends this installation's lifetime. -/
def Checkpoint (c : Contract) (p : Compiled) (used : Slot.Footprint)
    (addr : Address) (words : List U256) (storage : Loc → U256) (r : Receipt t) : Prop :=
  (Retained r addr → Resident c p used addr words storage r.settled) ∧
  (¬Retained r addr → r.settled.account addr = {})

theorem Resident.checkpoint (h : Resident c p used addr words storage w)
    (settled : r.settled = r.finalize w) :
    Checkpoint c p used addr words storage r := by
  have final := Preserved.finalize r w addr
  unfold Checkpoint Retained
  rw [settled]
  split at final
  · exact ⟨fun survives => False.elim (survives (by assumption)), fun _ => final⟩
  · exact ⟨fun _ => h.move final, fun removed => False.elim (removed (by assumption))⟩

namespace Lifetime

/-- A concrete transaction with an interpretation
of external accounts. The receipt must be produced from the preceding
settled world. It cannot supply the contract's source storage. -/
structure Call (addr : Address) where
  block : Evm.Block
  tx : Envelope
  receipt : Receipt tx
  outside : Outside addr receipt.entered
  external : Oracle

namespace Call

def source (x : Call addr) (c : Contract) (words : List U256) (storage : Loc → U256) :
    Except Failure (ByteArray × State) :=
  c.call (invocation x.tx x.block addr x.external words) x.tx.data (x.outside.state storage words)

/-- The next state is determined solely by the DSL result. -/
def commit (storage : Loc → U256) : Except Failure (ByteArray × State) → (Loc → U256)
  | .ok (_, s) => s.storage
  | .error _ => storage

def next (x : Call addr) (c : Contract) (words : List U256) (storage : Loc → U256) : Loc → U256 :=
  commit storage (x.source c words storage)

/-- Transaction and child funding obligations independent of the source layout. -/
structure Funded (build : Checked plan replies fuel share) (words : List U256)
    (w : Evm.World) (x : Call addr) : Prop where
  sent : x.tx.to = some addr
  billed : transact oracle x.tx x.block w = .ok x.receipt
  enough : (plan.ruleFor x.tx.data).val.budget.gas.eval x.receipt.otherGas ≤ x.tx.budget .prague
  children : ((inspector c build.program replies).infer fuel (plan.ruleFor x.tx.data).val.route).any Estimate.invokes →
    Replay.Children oracle w 0 (x.tx.budget .prague) (x.tx.warm x.block w addr)
      (.enter x.block (build.program.message x.tx addr words) x.receipt.entered)

structure Admissible (build : Checked plan replies fuel share) (used : Slot.Footprint)
    (words : List U256) (w : Evm.World) (storage : Loc → U256) (x : Call addr) : Prop
    extends Funded build words w x where
  covered : c.Covered used (invocation x.tx x.block addr x.external words) x.outside.models
    (machineChildren x.block (build.program.message x.tx addr words)) x.tx.data
    (x.outside.state storage words)

/-- Billed gas includes the Prague calldata floor. An open child budget
uses the gas actually charged to children. -/
def ceiling (x : Call addr) (plan : c.ResourcePlan) : Nat :=
  x.receipt.ceiling (plan.ruleFor x.tx.data).val.budget

structure Agrees (plan : c.ResourcePlan) (p : Compiled) (used : Slot.Footprint)
    (words : List U256) (w : Evm.World) (storage : Loc → U256) (x : Call addr) : Prop where
  before : Resident c p used addr words storage w
  outcome : Settled c used x.outside.models x.receipt (x.source c words storage)
  limits : (plan.ruleFor x.tx.data).val.budget.Holds 0 x.receipt.events
  gas : x.receipt.gasUsed ≤ x.ceiling plan
  checkpoint : Checkpoint c p used addr words (x.next c words storage) x.receipt

private theorem advance {R : Sim.Models addr} {result : Except Failure (ByteArray × State)}
    (back : Resident c p used addr words storage r.rollback)
    (exec : Installed c p addr words (Replay.result r.entered r.answer.result).world)
    (settled : Settled c used R r result) :
    Checkpoint c p used addr words (commit storage result) r := by
  cases result with
  | error => exact back.checkpoint settled.2
  | ok pair =>
    obtain ⟨data, state⟩ := pair
    obtain ⟨after, j, exit, related, world⟩ := settled
    rw [exit] at exec
    exact Resident.checkpoint ⟨exec, related.persistent⟩ world

theorem sound {x : Call addr} {build : Checked plan replies fuel share}
    (prior : Resident c build.program used addr words storage w)
    (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (separates : Hash.Separates keccakWords used c.layout)
    (ok : Admissible build used words w storage x) :
    Agrees plan build.program used words w storage x := by
  obtain ⟨back, entered, fresh⟩ := prior.enter ok.sent ok.billed
  have data : (build.program.message x.tx addr words).data = x.tx.data := by
    simp [Compiled.message, Envelope.message, ok.sent]
  have source : CallPremises c used (invocation x.tx x.block addr x.external words)
      x.outside.models (x.outside.state storage words) x.block
      (build.program.message x.tx addr words) x.receipt.entered :=
    ⟨separates, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, entered.slots.entry fresh x.outside _,
      by rw [data]; exact ok.covered⟩
  obtain ⟨outcome, limits, gas⟩ := build.call_sound (ctx := invocation x.tx x.block addr x.external)
    prior.installed.typed prior.installed.account ok.sent ordinary ok.billed
    ok.enough source ok.children
  obtain ⟨a, found, fits⟩ := build.report.estimate _ (plan.ruleFor x.tx.data).property.1
  have children := ok.children
  rw [found] at children
  obtain ⟨n, run⟩ := prior.installed.reference ok.sent ordinary ok.billed (plan.billed ok.billed) found fits
    ok.enough children
  have exec := entered.installed.execute n x.block (build.program.message x.tx addr words) .unbounded
  rw [run] at exec
  exact ⟨prior, outcome, limits, gas, advance back exec outcome⟩

end Call

/-- Evaluate observations along the DSL state trajectory. There is no
claim about calls to a later installation at a recycled address. -/
def Throughout (c : Contract) (words : List U256)
    (P : Evm.World → (Loc → U256) → Call addr → Prop) :
    Evm.World → (Loc → U256) → List (Call addr) → Prop
  | _, _, [] => True
  | w, storage, x :: xs =>
    P w storage x ∧ (Retained x.receipt addr →
      Throughout c words P x.receipt.settled (x.next c words storage) xs)

theorem calls {build : Checked plan replies fuel share}
    (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (separates : Hash.Separates keccakWords used c.layout)
    (xs : List (Call addr)) (prior : Resident c build.program used addr words storage w)
    (valid : Throughout c words (Call.Admissible build used words) w storage xs) :
    Throughout c words (Call.Agrees plan build.program used words) w storage xs := by
  induction xs generalizing w storage with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := valid
    have step := Call.sound prior ordinary separates head
    exact ⟨step, fun kept => ih (step.checkpoint.1 kept) (tail kept)⟩

/-- Read the result at any position of a funded history. The initial
storage for that call is the fold of the preceding DSL results. -/
theorem at_call {xs : List (Call addr)}
    (history : Throughout c words (Call.Agrees plan p used words) w storage xs)
    (earlier : List (Call addr)) (x : Call addr) (suffix : List (Call addr))
    (position : xs = earlier ++ x :: suffix)
    (live : ∀ y ∈ earlier, Retained y.receipt addr) :
    let prior := earlier.foldl (fun _ y => y.receipt.settled) w
    let stored := earlier.foldl (fun s y => y.next c words s) storage
    Call.Agrees plan p used words prior stored x := by
  subst xs
  induction earlier generalizing w storage with
  | nil => exact history.1
  | cons y ys ih =>
    exact ih (fun z mem => live z (List.mem_cons_of_mem _ mem))
      (history.2 (live y List.mem_cons_self))

/-- Lift a storage invariant over the source calls to the final installed
account. Only successful handlers need a preservation proof. Every receipt,
including a revert, contributes to the gas total. -/
theorem Throughout.finish {xs : List (Call addr)}
    (history : Throughout c words (Call.Agrees plan p used words) w storage xs)
    (installed : Resident c p used addr words storage w)
    (live : ∀ x ∈ xs, Retained x.receipt addr)
    (invariant : (Loc → U256) → Prop) (initial : invariant storage)
    (step : ∀ x ∈ xs, ∀ before data post, invariant before →
      x.source c words before = .ok (data, post) → invariant post.storage) :
    let finalWorld := xs.foldl (fun _ x => x.receipt.settled) w
    let finalStore := xs.foldl (fun s x => x.next c words s) storage
    Resident c p used addr words finalStore finalWorld ∧ invariant finalStore ∧
      (xs.map fun x => x.receipt.gasUsed).sum ≤ (xs.map fun x => x.ceiling plan).sum := by
  induction xs generalizing w storage with
  | nil => exact ⟨installed, initial, Nat.le_refl 0⟩
  | cons x xs ih =>
    obtain ⟨agrees, rest⟩ := history
    have kept := live x List.mem_cons_self
    have after : invariant (x.next c words storage) := by
      unfold Call.next
      cases outcome : x.source c words storage with
      | error => exact initial
      | ok pair =>
        obtain ⟨data, post⟩ := pair
        exact step x List.mem_cons_self storage data post initial outcome
    obtain ⟨resident, last, gas⟩ := ih (rest kept) (agrees.checkpoint.1 kept)
      (fun y h => live y (List.mem_cons_of_mem _ h)) after
      (fun y h => step y (List.mem_cons_of_mem _ h))
    exact ⟨resident, last, by
      simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add agrees.gas gas⟩

/-- The continuation starts from the immutable values and persistent
fields returned by the source constructor. It is available for every
finite history meeting the route, funding and external requirements. -/
def Follows (build : Checked plan replies fuel share) (used : Slot.Footprint)
    (addr : Address) (r : Receipt t) : Except Failure State → Prop
  | .error _ => r.success = false
  | .ok s =>
    Checkpoint c build.program used addr s.immutables s.storage r ∧
    (Retained r addr → ∀ xs : List (Call addr),
      Throughout c s.immutables (Call.Admissible build used s.immutables) r.settled s.storage xs →
      Throughout c s.immutables (Call.Agrees plan build.program used s.immutables) r.settled s.storage xs)

theorem follows {build : Checked plan replies fuel share} {R : Sim.Models addr}
    {result : Except Failure State}
    (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (separates : Hash.Separates keccakWords used c.layout)
    (settled : Deployment.Settled c build.program used R r result) :
    Follows build used addr r result := by
  cases result with
  | error failure =>
    have reverted := settled.1
    simp [Follows, Receipt.success, reverted]
  | ok s =>
    obtain ⟨after, j, _, related, installed, final⟩ := settled
    have post := Resident.checkpoint ⟨installed, (related.install _).persistent⟩ final
    exact ⟨post, fun kept xs => calls ordinary separates xs (post.1 kept)⟩

end Lifetime

/-- A successful analysis yields both pieces of evidence needed to
fund creation. A manual capacity proof can use the same type. -/
structure Checked.Creation (build : Checked plan replies fuel share) where
  cost : Estimate
  estimated : Deployment.estimate build.program replies fuel = some cost
  capacity : Capacity.Constructor c build.program
  budget : Budget
  fits : (Deployment.cost c build.program cost).Fits budget

def Checked.creationFrom (build : Checked plan replies fuel share) (cost : Option Estimate)
    (inspected : Deployment.estimate build.program replies fuel = cost)
    (choose : Estimate → Budget := Estimate.budget) :
    Except String build.Creation :=
  match cost with
  | none => .error "Constructor resource analysis inconclusive."
  | some cost =>
    if safe : Capacity.constructor .prague c build.program.runtime.size then
      let a := Deployment.cost c build.program cost
      let budget := choose a
      if fits : a.permits budget then
        .ok ⟨cost, inspected, Capacity.constructor_sound safe, budget, Estimate.permits_iff.mp fits⟩
      else .error s!"Cannot certify deployment including code deposit. Inferred {repr a.budget}."
    else .error "Constructor capacity inconclusive. Supply a proof of allocation safety."

def Checked.creation (build : Checked plan replies fuel share)
    (choose : Estimate → Budget := Estimate.budget) :
    Except String build.Creation :=
  build.creationFrom (Deployment.estimate build.program replies fuel) rfl choose

/-- The protocol refused the computed address before running init code.
This costs the full grant and cannot install new code. -/
structure Deployment.Refused (t : Envelope) (b : Evm.Block) (w : Evm.World)
    (r : Receipt t) : Prop where
  refusal : (t.prepaid b w).beginCreation t.sender (t.target w) t.value = .refused r.rollback
  failed : r.success = false
  gas : r.gasUsed = t.gas
  rollback : r.settled = r.finalize r.rollback

theorem Deployment.opening {b : Evm.Block}
    (creation : t.to = none) (billed : transact oracle t b w = .ok r) :
    Refused t b w r ∨ ∃ start, Opens t b w r.rollback start := by
  have tx := Evm.Fork.conformance billed
  rcases tx.origin with ⟨_, refused, spent, failed, _⟩ | ⟨req, init, _⟩
  · left
    have credit : r.authorizationRefund = 0 := by
      rw [tx.authorization]
      have empty := tx.admitted.authorizations creation
      simp [Envelope.authorized, empty]
    have left := r.exhausted
    obtain ⟨_, ⟨_, exit, _⟩, _, _, _, _⟩ := r
    cases exit <;> try contradiction
    exact ⟨refused, rfl, left rfl spent credit, rfl⟩
  · exact .inr ⟨req.world, init.creation creation⟩

/-- Requirements only for a constructor the EVM actually enters. -/
structure Checked.Creation.Funded {build : Checked plan replies fuel share}
    (init : build.Creation) (b : Evm.Block) (w : Evm.World) (r : Receipt t) (start : Evm.World) :
    Prop where
  enough : init.budget.gas.eval (Deployment.otherGas r) ≤ t.budget .prague
  children : init.cost.invokes → Replay.Children oracle w 0 (t.budget .prague) (t.warm b w (t.target w))
    (.enter b (Deployment.message t w) start)

structure Checked.Creation.Input {build : Checked plan replies fuel share}
    (init : build.Creation) (used : Slot.Footprint)
    (b : Evm.Block) (w : Evm.World) (r : Receipt t) (args : ByteArray)
    (external : Oracle) {start : Evm.World} (outside : Outside (t.target w) start) : Prop
    extends init.Funded b w r start where
  covered : c.CtorCovered used (invocation t b (t.target w) external) outside.models
    (machineChildren b (Deployment.message t w)) args (outside.state (fun _ => 0) [])

/-- End-to-end agreement for a billed deployment and all subsequent
admissible transactions during this installation. Constructor arguments
may be malformed. The caller supplies no source storage, representation
proof, installed bytes or immutable typing evidence. -/
theorem Checked.deploy_calls_sound (build : Checked plan replies fuel share)
    (init : build.Creation) {b : Evm.Block} {args : ByteArray}
    {external : Oracle} {outside : ∀ u, Outside (t.target w) u}
    (creation : t.to = none) (payload : t.data = build.program.creation ++ args)
    (ordinary : t.target w ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact oracle t b w = .ok r)
    (separates : Hash.Separates keccakWords used c.layout)
    (input : ∀ start, Deployment.Opens t b w r.rollback start →
      init.Input used b w r args external (outside start)) :
    Deployment.Refused t b w r ∨
    ∃ start, Deployment.Opens t b w r.rollback start ∧
      let result := c.deploy (invocation t b (t.target w) external) args
        ((outside start).state (fun _ => 0) [])
      Deployment.Holds init.budget r ∧
      r.gasUsed ≤ max (Evm.Fork.prague.fees.floor t) (t.intrinsic .prague + init.budget.gas.eval (Deployment.otherGas r)) ∧
      Deployment.Settled c build.program used (outside start).models r result ∧
      Lifetime.Follows build used (t.target w) r result := by
  rcases Deployment.opening creation billed with refused | ⟨start, opened⟩
  · exact .inl refused
  have ok := input start opened
  obtain ⟨fresh, empty⟩ := opened.initial (c := c) (used := used)
  obtain ⟨_, budget, gas, settled⟩ := Deployment.metered build.compiled creation payload billed opened
    init.estimated init.fits ok.enough init.capacity separates (empty.entry fresh (outside start) [])
    ok.covered ok.children
  exact .inr ⟨start, opened, budget, gas, settled, Lifetime.follows ordinary separates settled⟩

end Omegyu.Compile
