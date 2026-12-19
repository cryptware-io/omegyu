import Omegyu.Compile.Resources.Network
import Omegyu.Evm.Resource.Stack.Formula

/-!
# Resource contracts at an external call

A dependency describes requests and a sufficient condition for their cost.
It applies only at reached calls of the current frame. The condition may be
a binding to another compiled endpoint or a limit on a foreign settlement.
-/

namespace Omegyu.Evm.Gas

/-- An unknown implementation can have a known spend even when the
caller offers it more gas. Bound its peaks by its bill, including faults. -/
theorem Bounds.of_spend {grant left gas start : Nat} (bill : Ledger grant left start)
    (spent : bill.events.gross ≤ gas) (empty : start = 0 := by rfl) : (Bounds.protocol gas).Covers bill.events := by
  subst start
  have paid := bill.paid
  have available := bill.budget
  refine peaks.mpr ⟨spent, bill.bounds.1, Memory.affordable.mpr ?_⟩
  omega

end Omegyu.Evm.Gas

namespace Omegyu.Compile

open Evm.Gas Evm.Gas.Replay

/-- A typed destination and the gas needed to fund its implementation. -/
structure Demand where
  target : Address
  method : Sig
  gas : Nat

namespace Demand

/-- Source offers are independent of visit counts. Keep the selector and
any known destination so another method's cap cannot fund this one. -/
structure Offer where
  target : Option Address
  method : Option Sig
  gas : CallGas
  bonus : Nat

private def literal {τ} : Expr Blank τ → Option τ.denote
  | .const v => some v
  | _ => none

private def bonus (amount : Expr Blank .u256) : Nat :=
  if (literal amount).getD 0 = 0 then 0 else 2300

def offers {ι : Operand} : {τ : Ty} → Stmt Blank ι τ → List Offer
  | _, .call to sig value _ gas =>
    let extra := match value with
      | .none => 0
      | .some amount _ => bonus amount
    [⟨literal to, some sig, gas, extra⟩]
  | _, .staticCall _ gas | _, .delegateCall _ gas | _, .rawCall _ gas => [⟨none, none, gas, 0⟩]
  | _, _ => []

def inventory (e : Endpoint calls) (sig : Sig) : List Offer :=
  (e.contract.methods.find? sig.reaches).toList.flatMap fun m =>
    Stmt.gather offers (Fn.blank m.body)

/-- Check each compatible fixed request. A dynamic payment can be
zero. Credit the extra stipend only for a known nonzero payment. -/
def accepts (need : Demand) (site : Offer) : Bool :=
  match site.gas with
  | .all => true
  | .request n _ =>
    site.target.any (· != need.target) || site.method.any (· != need.method) ||
      decide (need.gas ≤ n + site.bonus)

def check (sites : List Offer) (needs : List Demand) :
    Except String (PLift (∀ s ∈ sites, ∀ d ∈ needs, d.accepts s)) :=
  match found : sites.find? (fun s => !(needs.all (·.accepts s))) with
  | none => .ok ⟨by
      intro s mem
      have all := List.find?_eq_none.mp found s mem
      simpa using all⟩
  | some s =>
    let required := needs.filter (fun d => !d.accepts s)
    .error (String.intercalate "\n" (required.map fun need =>
      s!"{need.method.name} needs {need.gas} gas for its certificate. " ++
      s!"The caller requests {s.gas.word.toNat} with {s.bonus} guaranteed stipend."))

/-- Even a sufficient constant operand can be clipped. Both parts are
necessary and sufficient for the actual child to receive the bound. -/
theorem funded_iff {oracle : Evm.Gas.Oracle} {w u : Evm.World} {d g left : Nat} {j j' : Journal}
    {o : Evm.Outcome} {f : Evm.Frame} {sub : Evm.Subcall} (need : Nat)
    (hit : Call oracle w d g j f sub o u j' left) :
    let available := g - Evm.Fork.prague.spec.debit w j f
    let extra := if payment (opcode f) f.stack = 0 then 0 else 2300
    need ≤ grant w j g f ↔
      need ≤ (Evm.Prague.word f.stack 0).toNat + extra ∧
      need ≤ available - available / 64 + extra := by
  rw [hit.forwarded.2]
  dsimp only
  omega

end Demand

structure Dependency (calls : Calls) where
  demands : List Demand := []
  cost : CallBound
  accepts : {g : Nat} → Evm.Gas.Request g → Answer g 0 → Prop
  sound : ∀ {g} {r : Evm.Gas.Request g} {out : Answer g 0}, Evm.Fork.Child calls.oracle r out →
    accepts r out → cost.Holds out.ledger.events out.result.visible

namespace Dependency

variable {calls : Calls} {s : Site} {dep : Dependency calls}

def Applies (dep : Dependency calls) (s : Site) : Prop :=
  ∀ ⦃g⦄ ⦃r : Evm.Gas.Request g⦄ ⦃out : Answer g 0⦄ ⦃budget⦄,
    Edge calls.oracle s r out budget → dep.accepts r out

/-- Depth refusals have an empty bill and reply. All other settlements
are actual execution edges, including failed and reverted calls. -/
theorem Applies.limits (h : dep.Applies s) :
    LimitsChildren calls.oracle s.original s.depth s.initial s.journal s.root dep.cost := by
  intro g j f sub o u j' left budget here hit warm access xs settled
  obtain ⟨⟨a, site⟩, action⟩ := message_boundary hit.ordinary hit.step
  by_cases deep : Evm.callDepth ≤ s.depth
  · have capped : Evm.Fork.prague.system.callDepth ≤ s.depth := deep
    simp only [Evm.Gas.enter, capped, ↓reduceIte] at settled
    cases settled
    exact ⟨⟨Nat.zero_le _, by simp⟩, Nat.zero_le _⟩
  · have room : ¬Evm.Fork.prague.system.callDepth ≤ s.depth := deep
    simp only [Evm.Gas.enter, action, room, ↓reduceIte] at settled
    cases settled with
    | completed priced =>
      rename_i ans
      exact dep.sound priced (h (.called here hit (Nat.lt_of_not_ge deep) site access ans priced))

def empty : Dependency calls where
  cost := ⟨⟨0, 0, 0⟩, 0⟩
  accepts _ _ := False
  sound _ h := h.elim

/-- Take a maximum over possible targets of a call. Each alternative
retains its own premises, including the target and selected method. -/
def either (a b : Dependency calls) : Dependency calls where
  demands := a.demands ++ b.demands
  cost := ⟨a.cost.total.join b.cost.total, max a.cost.reply b.cost.reply⟩
  accepts r out := a.accepts r out ∨ b.accepts r out
  sound child choice := by
    rcases choice with x | y
    · obtain ⟨paid, size⟩ := a.sound child x
      exact ⟨paid.weaken ⟨Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..⟩,
        Nat.le_trans size (Nat.mul_le_mul_left _ (Nat.le_max_left ..))⟩
    · obtain ⟨paid, size⟩ := b.sound child y
      exact ⟨paid.weaken ⟨Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..⟩,
        Nat.le_trans size (Nat.mul_le_mul_left _ (Nat.le_max_right ..))⟩

/-- Leave a foreign bill and reply length as parameters. Neither the
calldata selector nor a successful return type establishes these limits. -/
def external (addr : Address) (sig : Sig) (gas replyWords : Nat) : Dependency calls where
  cost := ⟨.protocol gas, replyWords⟩
  accepts r out := r.msg.codeAddress = some addr ∧
    (Resources.Route.method sig).Selects r.msg.data ∧
    out.ledger.events.gross ≤ gas ∧ out.result.visible.outputSize ≤ 32 * replyWords
  sound _ h := ⟨Bounds.of_spend _ h.2.2.1, h.2.2.2⟩

end Dependency
end Omegyu.Compile
