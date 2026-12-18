import Omegyu.Compile.Resources.Equation
import Omegyu.Compile.Resources.Domain

/-!
# Checking cost formulas for a specified family of transactions

A case supplies the constructor inputs, starting world and method
arguments. The checker deploys the compiled bytes before each call.
The certificate covers each generated case in its interval. It makes
no claim about other states, payloads or senders of the same size.
The control passed. Evaluating the price at zero for every size broke
`Build.checkCases`. Excluding singletons broke `Build.checkStudy`.
-/

namespace Omegyu
open Evm.Gas Resources

namespace Resources

/-- The optional preparation step can fund the deployed contract before
the measured call. Gas limits apply to each transaction separately. -/
structure Scenario (c : Contract) (sig : Sig) where
  sender : Address
  constructor : Values c.ctorParams
  args : Values sig.params
  world : Evm.World := {}
  block : Evm.Block := {}
  gas : Nat := 10_000_000
  prepare : Address → Evm.World → Except String Evm.World := fun _ => .ok

variable {c : Contract} {sig : Sig}

def Scenario.creation (s : Scenario c sig) (p : Compile.Compiled) : Envelope :=
  { sender := s.sender, gas := s.gas, to := none,
    data := p.creation ++ wordBytes (Values.encode c.ctorParams s.constructor) }

def Scenario.call (s : Scenario c sig) (target : Address) : Envelope :=
  { sender := s.sender, gas := s.gas, to := some target,
    data := (Request.method sig (Values.encode sig.params s.args)).data }

end Resources

namespace Compile

variable {c : Contract} {sig : Sig} {calls : Calls} {fuel : Nat} {share : Bool}

structure Run (q : Build c calls fuel share) (s : Scenario c sig) where
  deployed : q.Bill (s.creation q.program) s.block s.world
  installed : deployed.receipt.success
  ready : Evm.World
  prepared : s.prepare deployed.receipt.target deployed.receipt.settled = .ok ready
  called : q.Bill (s.call deployed.receipt.target) s.block ready
  success : called.receipt.success

def Build.runCase (q : Build c calls fuel share) (s : Scenario c sig) :
    Except String (Run q s) := do
  let d ← q.bill (s.creation q.program) s.block s.world
  if hd : d.receipt.success then
    match h : s.prepare d.receipt.target d.receipt.settled with
    | .error why => throw why
    | .ok w =>
      let a ← q.bill (s.call d.receipt.target) s.block w
      if ha : a.receipt.success then return ⟨d, hd, w, h, a, ha⟩
      else throw "The measured call failed."
  else throw "Deployment failed."

/-- Each witness includes two successful metered executions, both tied
to the compiled contract. The formula constrains gross execution gas. -/
def Build.CheckedCase (q : Build c calls fuel share)
    (sample : Nat → Except String (Scenario c sig)) (price : Nat → Budget) (n : Nat) : Prop :=
  ∃ s, sample n = .ok s ∧ ∃ x : Run q s, (price n).Holds 0 x.called.receipt.events

private def Build.checkCases (q : Build c calls fuel share)
    (sample : Nat → Except String (Scenario c sig)) (price : Nat → Budget) :
    (ns : List Nat) → Except String (PLift (∀ n ∈ ns, q.CheckedCase sample price n))
  | [] => .ok ⟨by simp⟩
  | n :: ns => do
    match chosen : sample n with
    | .error msg => throw s!"At size {n}, {msg}"
    | .ok s =>
      let x ← (q.runCase s).mapError fun msg => s!"At size {n}, {msg}"
      if fits : (price n).Holds 0 x.called.receipt.events then
        let tail ← q.checkCases sample price ns
        return ⟨List.forall_mem_cons.mpr ⟨⟨s, chosen, x, fits⟩, tail.down⟩⟩
      else
        let r := x.called.receipt
        throw s!"At size {n}, execution exceeded the equation. Local gas {r.own.gas}, child gas {r.otherGas}, memory {r.own.memory}, stack {r.own.stack}."

/-- The equation holds on the specified deployments. The endpoints
must be ordered, so a vacuous interval cannot certify an example. -/
def Build.CaseStudy (q : Build c calls fuel share) (domain : Span)
    (sample : Nat → Except String (Scenario c sig)) (price : Nat → Budget) : Prop :=
  domain.lo ≤ domain.hi ∧ ∀ n, domain.Contains n → q.CheckedCase sample price n

def Build.checkStudy (q : Build c calls fuel share) (domain : Span)
    (sample : Nat → Except String (Scenario c sig)) (price : Nat → Budget) (points : Nat) :
    Except String (PLift (q.CaseStudy domain sample price)) := do
  if ok : domain.lo ≤ domain.hi then
    unless domain.hi + 1 - domain.lo ≤ points do throw "Increase points or reduce the case range."
    let evidence ← q.checkCases sample price domain.values
    return ⟨ok, fun _ h => evidence.down _ (Span.mem h)⟩
  else throw "The minimum case size exceeds the maximum."

end Compile
end Omegyu
