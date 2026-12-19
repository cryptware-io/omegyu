import Omegyu.Compile.Law.Sound.History
import Omegyu.Logic.TransitionSystem

/-!
# Transition systems for installed code

Each call starts from the current world and logical store. Its receipt
comes from Prague execution. The source determines the next logical store.
An environment event has its own relation on both worlds and stores.

With passing controls, allowing a deleted account to continue or
keeping the pre-call state broke `Installation.invariant`. Starting
from the entry world broke `Checked.installation`.
-/

namespace Omegyu.Compile

open Evm.Gas

universe u

variable {c : Contract} {addr : Address} {used : Slot.Footprint} {words : List U256}
  {oracle : Evm.Gas.Oracle .prague} {replies : Stack.Replies oracle}
  {plan : c.ResourcePlan} {share : Bool} {fuel : Nat}
  {build : Checked plan replies fuel share} {E : Type u}

namespace Lifetime

/-- Observe any account in the settled world. Use the logical storage
for typed reads of the contract being followed. -/
structure Position where
  world : Evm.World
  storage : Loc → U256

/-- The installation is fixed for the lifetime of the proof. -/
structure Installation (build : Checked plan replies fuel share) (used : Slot.Footprint)
    (addr : Address) (words : List U256) where
  first : Position
  resident : Resident c build.program used addr words first.storage first.world
  ordinary : addr ∉ Evm.Fork.prague.system.precompiles
  separates : Hash.Separates keccakWords used c.layout

/-- Decide which calls to study and how other activity may affect the
installation. Admitting a call still requires the compiler premises.
The default excludes intervening activity. -/
structure Rules (addr : Address) (E : Type u) where
  allow : Position → Call addr → Prop := fun _ _ => True
  environment : Position → E → Position → Prop := fun _ _ _ => False

def Call.advance (x : Call addr) (c : Contract) (words : List U256) (s : Position) : Position :=
  ⟨x.receipt.settled, x.next c words s.storage⟩

/-- A call that deletes the account has no successor in this installation. -/
def Installation.system (i : Installation build used addr words) (rules : Rules addr E) :
    TransitionSystem Position (Sum (Call addr) E) where
  initial s := s = i.first
  step s event t := match event with
    | .inl x => x.Admissible build used words s.world s.storage ∧ rules.allow s x ∧
        Retained x.receipt addr ∧ t = x.advance c words s
    | .inr e => rules.environment s e t

/-- Keep the physical representation alongside any assertion about
the world, including relations between several accounts. -/
structure Established (c : Contract) (p : Compiled) (used : Slot.Footprint)
    (addr : Address) (words : List U256) (P : Position → Prop) (s : Position) : Prop where
  resident : Resident c p used addr words s.storage s.world
  holds : P s

/-- The compiler discharges call agreement and preservation of the
installation. The application proves its own property and accounts for
any admitted intervening effects. -/
theorem Installation.invariant (i : Installation build used addr words)
    (rules : Rules addr E) (P : Position → Prop) (initial : P i.first)
    (call : ∀ (s : Position) (x : Call addr),
      x.Admissible build used words s.world s.storage → rules.allow s x →
      Retained x.receipt addr → x.Agrees plan build.program used words s.world s.storage →
      P s → P (x.advance c words s))
    (other : ∀ s e t, rules.environment s e t →
      Established c build.program used addr words P s →
      Established c build.program used addr words P t) :
    (i.system rules).Invariant (Established c build.program used addr words P) where
  initial s start := by
    change s = i.first at start
    subst s
    exact ⟨i.resident, initial⟩
  preserve s event t step prior := by
    cases event with
    | inl x =>
      obtain ⟨paid, allowed, live, rfl⟩ := step
      have agrees := Call.sound prior.resident i.ordinary i.separates paid
      exact ⟨agrees.checkpoint.1 live, call s x paid allowed live agrees prior.holds⟩
    | inr e => exact other s e t step prior

end Lifetime

open Lifetime

/-- Recover the initial state from the billed deployment. No balance
policy or choice of observation is needed to open the installation. -/
theorem Checked.installation (build : Checked plan replies fuel share) (init : build.Creation)
    {t : Envelope} {r : Receipt t} {b : Evm.Block} {w : Evm.World}
    {args : ByteArray} {external : Oracle} {outside : ∀ u, Outside (t.target w) u}
    (creation : t.to = none) (payload : t.data = build.program.creation ++ args)
    (ordinary : t.target w ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact oracle t b w = .ok r)
    (separates : Hash.Separates keccakWords used c.layout)
    (input : ∀ start, Deployment.Opens t b w r.rollback start →
      init.Input used b w r args external (outside start))
    (success : r.success = true) (live : Retained r (t.target w)) :
    ∃ start s, Deployment.Opens t b w r.rollback start ∧
      c.deploy (invocation t b (t.target w) external) args
        ((outside start).state (fun _ => 0) []) = .ok s ∧
      Deployment.Settled c build.program used (outside start).models r (.ok s) ∧
      ∃ i : Lifetime.Installation build used (t.target w) s.immutables,
        i.first = ⟨r.settled, s.storage⟩ := by
  rcases build.deploy_calls_sound init creation payload ordinary billed separates input with
    refused | ⟨start, opened, _, _, settled, follows⟩
  · rw [refused.failed] at success
    contradiction
  cases run : c.deploy (invocation t b (t.target w) external) args
      ((outside start).state (fun _ => 0) []) with
  | error f =>
    rw [run] at follows
    rw [show r.success = false from follows] at success
    contradiction
  | ok s =>
    rw [run] at follows settled
    exact ⟨start, s, opened, run, settled,
      ⟨⟨r.settled, s.storage⟩, follows.1.1 live, ordinary, separates⟩, rfl⟩

end Omegyu.Compile
