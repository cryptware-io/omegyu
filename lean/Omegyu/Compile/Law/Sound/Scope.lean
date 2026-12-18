import Omegyu.Compile.Law.Lower.Requirements
import Omegyu.Compile.Law.Sound.History

/-!
# Checked storage for an installation and its transaction history

Check one union of the accesses of the constructor and all calls. Checking
each call separately would miss, for example, a write in one transaction
that corrupts a list first read by a later one. The external model may
supply a larger domain to include effects of callbacks.
-/

namespace Omegyu.Compile

open Evm.Gas Resources Sim

/-- The footprint can be computed or supplied with an independent separation proof. -/
structure StorageScope (layout : Layout) (xs : List Slot.Access) where
  used : Slot.Footprint
  separates : Hash.Separates keccakWords used layout
  includes : ∀ a ∈ xs, used a.region a.input a.offset

namespace StorageScope

variable {l : Layout} {xs : List Slot.Access}

def check (layout : Layout) (slots : List Slot.Access) :
    Except String (StorageScope layout slots) :=
  if h : Hash.Separates keccakWords (Slot.footprint slots) layout then
    .ok ⟨Slot.footprint slots, h, fun _ mem => mem⟩
  else .error "storage overlap between reserved or hash-derived words in the same region"

theorem exact (scope : StorageScope l xs) :
    Hash.Separates keccakWords (Slot.footprint xs) l where
  entries := fun ha hb => scope.separates.entries (scope.includes _ ha) (scope.includes _ hb)
  clear := fun ha => scope.separates.clear (scope.includes _ ha)

theorem accepts_iff (layout : Layout) (slots : List Slot.Access) :
    (check layout slots).isOk = true ↔ Nonempty (StorageScope layout slots) := by
  unfold check
  split
  · rename_i h
    exact ⟨fun _ => ⟨⟨_, h, fun _ mem => mem⟩⟩, fun _ => rfl⟩
  · rename_i bad
    exact ⟨(by intro h; cases h), fun ⟨scope⟩ => False.elim (bad scope.exact)⟩

def restrict (scope : StorageScope l xs) {ys : List Slot.Access} (sub : ys ⊆ xs) :
    StorageScope l ys :=
  ⟨scope.used, scope.separates, fun a h => scope.includes a (sub h)⟩

theorem covers (scope : StorageScope l xs) {req : Requirements} {A : Requirements.External}
    (sub : req.slots ⊆ xs) (external : ∀ p ∈ req.sites, A p.1 p.2) :
    req.Holds scope.used A :=
  ⟨(scope.restrict sub).includes, external⟩

end StorageScope

variable {c : Contract} {addr : Address} {w : Evm.World}
  {used : Slot.Footprint} {words : List U256} {storage : Loc → U256}
  {oracle : Evm.Gas.Oracle .prague} {replies : Stack.Replies oracle}
  {plan : c.ResourcePlan} {share : Bool} {fuel : Nat} {t : Envelope} {r : Receipt t}

namespace Lifetime

def Call.requirements (x : Call addr) (c : Contract) (words : List U256) (storage : Loc → U256) :
    Requirements :=
  Requirements.call c (invocation x.tx x.block addr x.external words) x.tx.data
    (x.outside.state storage words)

/-- Collect the same source path as `Throughout`, stopping at deletion. -/
def observations (c : Contract) (words : List U256) :
    (Loc → U256) → List (Call addr) → Requirements
  | _, [] => {}
  | storage, x :: xs =>
    (x.requirements c words storage).merge <|
      if addr ∈ (x.receipt.answer.result.journal {}).deletions then {}
      else observations c words (x.next c words storage) xs

/-- External obligations apply only to the sites the source actually visits. -/
def Call.Supported (build : Checked plan replies fuel share) (used : Slot.Footprint)
    (words : List U256) (w : Evm.World) (storage : Loc → U256) (x : Call addr) : Prop :=
  Funded build words w x ∧
  ∀ p ∈ (x.requirements c words storage).sites,
    Interacts (Sim.World c.layout used x.outside.models)
      { invocation x.tx x.block addr x.external words with input := x.tx.data }
      (machineChildren x.block (build.program.message x.tx addr words)) p.1 p.2

theorem admissible {build : Checked plan replies fuel share} {xs : List (Call addr)}
    (included : ∀ a ∈ (observations c words storage xs).slots, used a.region a.input a.offset)
    (support : Throughout c words (Call.Supported build used words) w storage xs) :
    Throughout c words (Call.Admissible build used words) w storage xs := by
  induction xs generalizing w storage with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨⟨paid, sites⟩, rest⟩ := support
    rw [observations, Requirements.merge] at included
    refine ⟨⟨paid, (Requirements.call_iff ..).mpr ⟨?_, sites⟩⟩, fun kept => ?_⟩
    · exact fun a mem => included a (List.mem_append_left _ mem)
    · rw [ite_eq_right kept] at included
      exact ih (fun a mem => included a (List.mem_append_right _ mem)) (rest kept)

def continuation (c : Contract) (r : Receipt t) (xs : List (Call addr)) :
    Except Failure State → Requirements
  | .error _ => {}
  | .ok s =>
    if addr ∈ (r.answer.result.journal {}).deletions then {}
    else observations c s.immutables s.storage xs

/-- Only the initial world, external state and transactions are inputs.
Persistent fields and immutable values are computed from the source. -/
def requirements (c : Contract) (b : Evm.Block) (w : Evm.World) (r : Receipt t) (args : ByteArray)
    (external : Oracle) {start : Evm.World} (outside : Outside (t.target w) start)
    (xs : List (Call (t.target w))) : Requirements :=
  let ctx := invocation t b (t.target w) external
  let st := outside.state (fun _ => 0) []
  (Requirements.creation c ctx args st).merge (continuation c r xs (c.deploy ctx args st))

/-- The union contains exactly the obligations up to deployment failure
or account deletion. The predicates may describe points, ranges and sites
independently. -/
def Observed (c : Contract) (used : Slot.Footprint) (A : Requirements.External)
    (C : Slot.Window → Prop) (r : Receipt t) (xs : List (Call addr)) :
    Except Failure State → Prop
  | .error _ => True
  | .ok s => Retained r addr → Throughout c s.immutables
      (fun _ st x => (x.requirements c s.immutables st).Checks used A C) r.settled s.storage xs

private theorem observations_iff (A : Requirements.External) (C : Slot.Window → Prop)
    (w : Evm.World) (xs : List (Call addr)) :
    (observations c words storage xs).Checks used A C ↔
      Throughout c words (fun _ st x => (x.requirements c words st).Checks used A C) w storage xs := by
  induction xs generalizing w storage with
  | nil => simp [observations, Throughout, Requirements.Checks, Requirements.empty]
  | cons x xs ih =>
    rw [observations, Requirements.checks_merge, Throughout]
    by_cases gone : addr ∈ (x.receipt.answer.result.journal {}).deletions
    · simp [gone, Retained, Requirements.Checks, Requirements.empty]
    · simp only [Retained, gone, not_false_eq_true, true_implies]
      exact and_congr_right fun _ => ih x.receipt.settled

theorem requirements_iff (A : Requirements.External) (C : Slot.Window → Prop)
    (b : Evm.Block) (w : Evm.World) (r : Receipt t) (args : ByteArray)
    (external : Oracle) {start : Evm.World} (outside : Outside (t.target w) start)
    (xs : List (Call (t.target w))) :
    (requirements c b w r args external outside xs).Checks used A C ↔
      let ctx := invocation t b (t.target w) external
      let st := outside.state (fun _ => 0) []
      (Requirements.creation c ctx args st).Checks used A C ∧
        Observed c used A C r xs (c.deploy ctx args st) := by
  simp only [requirements, Requirements.checks_merge]
  apply and_congr_right
  intro _
  cases c.deploy (invocation t b (t.target w) external) args (outside.state (fun _ => 0) []) with
  | error => simp [continuation, Observed, Requirements.Checks, Requirements.empty]
  | ok s =>
    by_cases gone : t.target w ∈ (r.answer.result.journal {}).deletions
    · simp [continuation, Observed, gone, Retained, Requirements.Checks, Requirements.empty]
    · simp only [continuation, Observed, Retained, gone, not_false_eq_true, true_implies]
      exact observations_iff A C r.settled xs

def Supported (build : Checked plan replies fuel share) (used : Slot.Footprint)
    (r : Receipt t) (xs : List (Call addr)) : Except Failure State → Prop
  | .error _ => True
  | .ok s => Retained r addr →
    Throughout c s.immutables (Call.Supported build used s.immutables) r.settled s.storage xs

def Agrees (build : Checked plan replies fuel share) (used : Slot.Footprint)
    (r : Receipt t) (xs : List (Call addr)) : Except Failure State → Prop
  | .error _ => r.success = false
  | .ok s =>
    Checkpoint c build.program used addr s.immutables s.storage r ∧
    (Retained r addr →
      Throughout c s.immutables (Call.Agrees plan build.program used s.immutables)
        r.settled s.storage xs)

theorem checked {build : Checked plan replies fuel share} {xs : List (Call addr)}
    {result : Except Failure State}
    (history : Follows build used addr r result)
    (included : ∀ a ∈ (continuation c r xs result).slots, used a.region a.input a.offset)
    (support : Supported build used r xs result) :
    Agrees build used r xs result := by
  cases result with
  | error => exact history
  | ok state =>
    refine ⟨history.1, fun kept => history.2 kept xs (admissible ?_ (support kept))⟩
    rwa [continuation, ite_eq_right kept] at included

end Lifetime

/-- A checked footprint discharges all storage obligations of the metered
theorem. A pre-entry refusal accesses no storage and is handled directly
by `Deployment.opening`. -/
theorem Checked.history_sound (build : Checked plan replies fuel share)
    (init : build.Creation) {b : Evm.Block} {args : ByteArray}
    {external : Oracle} {start : Evm.World} {outside : Outside (t.target w) start}
    {xs : List (Lifetime.Call (t.target w))}
    (scope : StorageScope c.layout (Lifetime.requirements c b w r args external outside xs).slots)
    (creation : t.to = none) (payload : t.data = build.program.creation ++ args)
    (ordinary : t.target w ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact oracle t b w = .ok r)
    (opened : Deployment.Opens t b w r.rollback start)
    (paid : init.Funded b w r start)
    (sites : ∀ p ∈ (Requirements.creation c (invocation t b (t.target w) external) args
        (outside.state (fun _ => 0) [])).sites,
      Interacts (Sim.World c.layout scope.used outside.models)
        { invocation t b (t.target w) external with input := .empty }
        (machineChildren b (Deployment.message t w)) p.1 p.2)
    (support : Lifetime.Supported build scope.used r xs
      (c.deploy (invocation t b (t.target w) external) args (outside.state (fun _ => 0) []))) :
    let result := c.deploy (invocation t b (t.target w) external) args (outside.state (fun _ => 0) [])
    Deployment.Holds init.budget r ∧
    r.gasUsed ≤ max (Evm.Fork.prague.fees.floor t) (t.intrinsic .prague + init.budget.gas.eval (Deployment.otherGas r)) ∧
    Deployment.Settled c build.program scope.used outside.models r result ∧
    Lifetime.Agrees build scope.used r xs result := by
  obtain ⟨fresh, empty⟩ := opened.initial (c := c) (used := scope.used)
  have covered := (Requirements.creation_iff scope.used c (invocation t b (t.target w) external)
    outside.models (machineChildren b (Deployment.message t w)) args (outside.state (fun _ => 0) [])).mpr
      (scope.covers (fun _ mem => List.mem_append_left _ mem) sites)
  obtain ⟨_, limits, gas, settled⟩ := Deployment.metered build.compiled creation payload billed opened
    init.estimated init.fits paid.enough init.capacity scope.separates (empty.entry fresh outside [])
    covered paid.children
  exact ⟨limits, gas, settled, Lifetime.checked
    (Lifetime.follows ordinary scope.separates settled)
    (fun a mem => scope.includes a (List.mem_append_right _ mem)) support⟩

end Omegyu.Compile
