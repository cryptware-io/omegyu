import Omegyu.Compile.Law.Sound.History
import Omegyu.Evm.Gas.Usage
import Omegyu.Evm.Resource.Pair
import Omegyu.Evm.Resource.Stack.Reply

/-!
# Resource evidence attached to compiled contracts

Keep inspection separate from the decision to require a fixed budget.
Every build covers creation, the installed methods and both rejection
routes. An unknown loop count can preclude a useful uniform ceiling.
The exact cost function then takes the transaction and its starting world.
Charging zero reply words for every call broke `wordBound`.
-/

namespace Omegyu

open Evm.Gas Resources

namespace Compile

/-- The link between the source and the bytes travels with every analysis.
Several input domains can share the same compilation. -/
structure Compilation (c : Contract) (share : Bool) (target : Target := .prague) where
  program : Compiled target
  compiled : compile c share target = .ok program

variable {c : Contract} {share : Bool} {calls : Calls} {fuel : Nat}

def Compilation.create (c : Contract) (share : Bool) (target : Target := .prague) :
    Except String (Compilation c share target) :=
  match emitted : compile c share target with
  | .error reason => .error reason
  | .ok p => .ok ⟨p, emitted⟩

/-- The two projections of one verified resource traversal. Replacing a
successful estimate with `none` broke `inspected` or `scaled` for both
runtime routes and creation. -/
structure Prices (img : Stack.Image) (calls : Calls) (fuel : Nat) (s : Stack.Tracked) where
  uniform : Option Estimate
  byReply : Option ReplyCost
  inspected : (Stack.checked img calls.replies).solve fuel s = uniform
  scaled : Stack.byReply img calls.replies fuel s = byReply

/-- The product algebra shares instruction decoding, abstract successors
and the memo table. Projection recovers each independent checker. -/
private def prices (img : Stack.Image) (calls : Calls) (fuel : Nat) :
    (s : Stack.Tracked) → Prices img calls fuel s :=
  let model := Stack.checked img calls.replies
  let alg := Stack.replyAlgebra img
  fun s =>
    let both := model.fold (Analysis.aggregate.pair alg) fuel s
    let exact := model.fold_pair Analysis.aggregate alg fuel s
    ⟨both.map Prod.fst, both.map Prod.snd, exact.1.symm, exact.2.symm⟩

/-- Delay the traversal until an estimate is requested. Both projections
force the same result, including the evidence for an inconclusive search. -/
structure ResourceEntry (c : Contract) (p : Compiled) (calls : Calls) (fuel : Nat) where
  route : Route
  prices : Thunk (Prices (Stack.image p.runtime) calls fuel { input := route.input })

namespace ResourceEntry

variable {p : Compiled} (e : ResourceEntry c p calls fuel)

def estimate : Option Estimate := e.prices.get.uniform
def byReply : Option ReplyCost := e.prices.get.byReply

theorem inspected : (inspector c p calls.replies).infer fuel e.route = e.estimate :=
  e.prices.get.inspected

theorem scaled : Stack.byReply (Stack.image p.runtime) calls.replies fuel
    { input := e.route.input } = e.byReply :=
  e.prices.get.scaled

end ResourceEntry

structure Certificate (c : Contract) (program : Compiled) (calls : Calls) (fuel : Nat) where
  entries : List (ResourceEntry c program calls fuel)
  inventory : entries.map ResourceEntry.route = routes c
  creation : Thunk (Prices (Stack.image program.creation) calls fuel { input := Route.receive.input })

namespace Certificate

variable {p : Compiled} (table : Certificate c p calls fuel)

def constructorCost : Option Estimate := table.creation.get.uniform
def constructorByReply : Option ReplyCost := table.creation.get.byReply

theorem inspected : Deployment.estimate p calls.replies fuel = table.constructorCost :=
  table.creation.get.inspected

theorem scaled : Stack.byReply (Stack.image p.creation) calls.replies fuel
    { input := Route.receive.input } = table.constructorByReply :=
  table.creation.get.scaled

end Certificate

def certificate (c : Contract) (p : Compiled) (calls : Calls) (fuel : Nat) :
    Certificate c p calls fuel :=
  let runtime := prices (Stack.image p.runtime) calls fuel
  let entry (route : Route) : ResourceEntry c p calls fuel :=
    ⟨route, Thunk.mk fun _ => runtime { input := route.input }⟩
  { entries := (routes c).map entry
    inventory := by simp [Function.comp_def, entry]
    creation := Thunk.mk fun _ =>
      prices (Stack.image p.creation) calls fuel { input := Route.receive.input } }

structure Build (c : Contract) (calls : Calls) (fuel : Nat) (share : Bool)
    extends Compilation c share, Certificate c program calls fuel

def Compilation.inspect (image : Compilation c share) (calls : Calls) (fuel : Nat) :
    Build c calls fuel share :=
  ⟨image, certificate c image.program calls fuel⟩

/-- Quantify over all installed immutable values, callers, access lists and
starting states. The caller supplies a bound on the selected observation.
The local ceiling adds actual child spending once, including failed calls. -/
def WordBound (c : Contract) (p : Compiled) (calls : Calls) (v : Stack.Measure)
    (accepts : ByteArray → Prop) (a : ReplyCost) : Prop :=
  ∀ (r : Nat) (value : c.ctorResult.denote) (b : Evm.Block) (msg : Evm.Message)
    (world original : Evm.World) (j : Journal) (g d : Nat),
    msg.code = p.runtime ++ wordBytes (c.ctorResult.encode value) →
    msg.static = false → accepts msg.data →
    let f := Evm.Frame.enter b msg world
    v.Limit calls.oracle original d g j f r →
    ∀ out : Answer g (active f),
      run calls.oracle original (g + 1) g (Nat.lt_succ_self _) d j f (Nat.zero_le _) = .ok out →
      (a.eval r).budget.Holds d out.ledger.events

theorem wordBound {p : Compiled} {v : Stack.Measure} {route : Route} {a upper : ReplyCost} {accepts : ByteArray → Prop}
    (selected : ∀ data, accepts data → route.Selects data)
    (found : v.analyze (Stack.image p.runtime) calls.replies fuel
      {input := route.input} = some a)
    (fits : ∀ r, (a.eval r).Fits (upper.eval r).budget) :
    WordBound c p calls v accepts upper := by
  intro r value b msg world original j g d code write input f limit out done
  have start := (inspector c p calls.replies).entry route value b msg world original j d
    code write (selected _ input)
  have covered := v.sound start found limit done
  conv at covered => arg 2; rw [entry_empty b msg world Evm.Fork.prague.isa.decode]
  exact covered.holds (fits r)

namespace Build

variable (build : Build c calls fuel share)

/-- Every calldata string selects a row, including empty and malformed calls. -/
theorem covers (data : ByteArray) :
    ∃ e ∈ build.entries, e.route = classify c data := by
  have h := classify_mem c data
  rw [← build.inventory] at h
  exact List.mem_map.mp h

/-- The estimate covers the execution even if the call reverts. -/
theorem bounded {e : ResourceEntry c build.program calls fuel} {a : Estimate}
    (known : e.estimate = some a) :
    Ensures c build.program e.route calls.oracle (a.Covers 0) :=
  (inspector c build.program calls.replies).covers (e.inspected.trans known)

/-- A reply-sensitive ceiling for the installed method, with actual
child spending added once. The premise is about the buffers in this
frame's metered execution. No promise about token behavior is needed. -/
theorem boundedByReply {e : ResourceEntry c build.program calls fuel} {curve : ReplyCost}
    (known : e.byReply = some curve) :
    WordBound c build.program calls .replies e.route.Selects curve :=
  wordBound (route := e.route) (fuel := fuel) (a := curve) (fun _ h => h)
    (e.scaled.trans known) (fun r => (curve.eval r).fits_budget)

/-- The constructor's reply formula reserves the deposit for the
whole runtime including its fixed immutable suffix. -/
theorem creationByReply {curve : ReplyCost} (known : build.constructorByReply = some curve)
    (r : Nat) (b : Evm.Block) (msg : Evm.Message) (args : ByteArray)
    (world original : Evm.World) (j : Journal) (g : Nat)
    (code : msg.code = build.program.creation ++ args) (empty : msg.data = .empty)
    (write : msg.static = false) :
    let f := Evm.Frame.enter b msg world
    let limit := (Deployment.cost c build.program (curve.eval r)).budget
    Stack.ReplyLimit calls.oracle original 0 g j f r →
    ∀ out : Answer g (active f),
      run calls.oracle original (g + 1) g (Nat.lt_succ_self _) 0 j f (Nat.zero_le _) = .ok out →
      out.ledger.events.gross + Deployment.deposit c build.program ≤
        limit.gas.eval (out.ledger.events.children 0).gross ∧
      (out.ledger.events.usage 0).memory ≤ limit.memory ∧
      (out.ledger.events.usage 0).stack ≤ limit.stack := by
  intro f limit room out done
  have start := Stack.enter (input := Route.receive.input) b world code
    (Route.input_holds write (by simp [Route.Selects, empty]))
  have cov := Stack.byReply_sound (s := { input := Route.receive.input })
    ⟨start, Stack.Access.blank_holds j (Evm.Frame.enter b msg world), Stack.Slice.empty _, Stack.Cells.empty, True.intro⟩
    (build.scaled.trans known) room done
  conv at cov => arg 2; rw [entry_empty b msg world Evm.Op.decode]
  have h := cov.holds (curve.eval r).fits_budget
  refine ⟨?_, h.2⟩
  have gas := h.1
  simp only [limit, Deployment.cost, Estimate.budget, Estimate.totalGas, Estimate.localGas,
    ReplyCost.eval, Option.map_none, GasLimit.eval] at gas ⊢
  omega

/-- Suffixes are constructor arguments at creation and immutable data
after deployment. Exact byte comparison also checks short inputs. -/
def Prefix (image bytes : ByteArray) : Prop := ∃ rest, bytes = image ++ rest

theorem prefix_iff (image bytes : ByteArray) :
    Prefix image bytes ↔ bytes = image ++ bytes.extract image.size bytes.size := by
  constructor
  · rintro ⟨rest, rfl⟩
    rw [ByteArray.size_append, extract_append_after _ _ _ (Nat.le_refl _)]
    simp
  · exact fun h => ⟨_, h⟩

instance (image bytes : ByteArray) : Decidable (Prefix image bytes) :=
  decidable_of_iff _ (prefix_iff image bytes).symm

/-- Check the actual code before certifying a concrete transaction.
Creation data can append arbitrary constructor arguments. A deployed
image can append the fixed number of immutable words. -/
def Targets (t : Envelope) (w : Evm.World) : Prop :=
  match t.to with
  | none => Prefix build.program.creation t.data
  | some addr =>
    let code := (w.account addr).code
    addr ∉ Evm.Fork.prague.system.precompiles ∧
      code.size = build.program.runtime.size + 32 * c.ctorResult.size ∧
      Prefix build.program.runtime code

instance (t : Envelope) (w : Evm.World) : Decidable (build.Targets t w) := by
  unfold Targets
  split <;> infer_instance

theorem installed {addr : Address} {words : List U256} {w : Evm.World} {t : Envelope}
    (live : Installed c build.program addr words w) (sent : t.to = some addr)
    (ordinary : addr ∉ Evm.Fork.prague.system.precompiles) :
    build.Targets t w := by
  obtain ⟨v, rfl⟩ := live.typed
  simp only [Targets, sent, live.account.code, ByteArray.size_append, size_wordBytes,
    Ty.length_encode _ v c.fixed]
  exact ⟨ordinary, trivial, _, rfl⟩

/-- A rejection has no receipt. A reverted or underfunded execution
does have a receipt, including its charge and failed status. -/
structure Bill (t : Envelope) (b : Evm.Block) (w : Evm.World) where
  targeted : build.Targets t w
  receipt : Receipt t
  ran : transact calls.oracle t b w = .ok receipt

def bill (t : Envelope) (b : Evm.Block) (w : Evm.World) :
    Except String (build.Bill t b w) :=
  if targeted : build.Targets t w then
    match ran : transact calls.oracle t b w with
    | .ok receipt => .ok ⟨targeted, receipt, ran⟩
    | .error _ => .error "The transaction did not produce a receipt."
  else .error "The transaction does not target the compiled creation or runtime image."

variable {build} {t : Envelope} {b : Evm.Block} {w : Evm.World}

theorem billed {r : Receipt t} (target : build.Targets t w)
    (ran : transact calls.oracle t b w = .ok r) :
    ∃ invoice, build.bill t b w = .ok invoice ∧ invoice.receipt = r := by
  unfold bill
  split
  · split
    · rename_i _ executed
      rw [ran] at executed
      cases executed
      exact ⟨_, rfl, rfl⟩
    · rename_i _ rejected
      rw [ran] at rejected
      contradiction
  · contradiction

/-- Net receipt gas plus the refund accounts for intrinsic gas, internal
work, every external debit and any floor adjustment. The stack and
memory figures are least upper bounds over all interpreted frames. -/
theorem Bill.exact (invoice : build.Bill t b w) {r : Receipt t}
    (ran : transact calls.oracle t b w = .ok r) :
    r.usage = invoice.receipt.usage ∧
    r.gasUsed + r.refund =
      t.intrinsic .prague + r.events.known + (r.events.external.map External.used).sum +
        r.floorAdjustment ∧
    (∀ n, r.stack ≤ n ↔ ∀ e ∈ r.events, e.height ≤ n) ∧
    (∀ n, r.memory ≤ n ↔ ∀ e ∈ r.events, e.size ≤ n) := by
  have same : r = invoice.receipt := Except.ok.inj (ran.symm.trans invoice.ran)
  exact ⟨congrArg Receipt.usage same, r.equation, fun _ => r.stack_le, fun _ => r.memory_le⟩

end Build
end Compile

/-- Compile once, with resource evidence for every entry point. Use
`certify` to require uniform ceilings and allocation safety as well. -/
def Contract.build (c : Contract) (calls : Compile.Calls := .prague)
    (fuel : Nat := 4096) (share : Bool := true) :
    Except String (Compile.Build c calls fuel share) := do
  return (← Compile.Compilation.create c share).inspect calls fuel

end Omegyu
