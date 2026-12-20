import Omegyu.Compile.Resources.MethodCost
import Omegyu.Logic.Invariant

/-!
# Behavior and cost of a registered dependency

Choose the address and the compiled endpoint once. The semantic proof
uses the endpoint's dispatcher. Every priced method uses the same image,
address and immutables. The caller still has to establish the actual
call mode, selection, funding and any nested requirements.

With passing controls, negating a promise, reversing implication and
starting at depth one broke `and`, `map` and `induction`. Using foreign
code for a registered endpoint broke `source_known` and `provides`.
Returning the callee's view of the stores broke `protects`.
-/

namespace Omegyu

/-- A promise about the oracle at every remaining call depth. -/
def World.Provides (w : World) (P : Oracle → Prop) : Prop :=
  ∀ depth, P (w.oracle depth)

namespace World.Provides

variable {w : World} {P Q : Oracle → Prop}

theorem and (p : w.Provides P) (q : w.Provides Q) : w.Provides (fun o => P o ∧ Q o) :=
  fun n => ⟨p n, q n⟩

theorem map (p : w.Provides P) (f : ∀ o, P o → Q o) : w.Provides Q :=
  fun n => f _ (p n)

/-- For mutually dependent contracts, prove the joint promise under
one smaller call depth. The base case must handle refusal. -/
theorem induction (base : P (w.oracle 0))
    (step : ∀ n, P (w.oracle n) → P (w.oracle (n + 1))) : w.Provides P :=
  fun n => Nat.rec base step n

end World.Provides

namespace Compile

variable {calls : Calls} {net : Network calls} {e : Endpoint calls}
  {addr : Address} {foreign : World}

/-- Registered code takes precedence over the foreign environment. -/
def Network.source (net : Network calls) (foreign : World := {}) : World :=
  { foreign with code := fun a => match net.lookup a with
    | some ep => some ep.contract.respond
    | none => foreign.code a }

theorem Network.source_known (known : net.lookup addr = some e) :
    (net.source foreign).code addr = some e.contract.respond := by
  simp [Network.source, known]

/-- A provider may depend on promises about other contracts. The proof
must work for every world with this code and those dependencies. -/
structure Provider (calls : Calls) where
  address : Address
  endpoint : Endpoint calls
  needs : Oracle → Prop := fun _ => True
  promise : Oracle → Prop
  prove : ∀ w : World, w.code address = some endpoint.contract.respond →
    w.Provides needs → w.Provides promise

namespace Provider

variable {p : Provider calls} {sig : Sig} {via : Option (Dependency calls)}

def Registered (p : Provider calls) (net : Network calls) : Prop :=
  net.lookup p.address = some p.endpoint

/-- Substitute the provider's verified behavior in a caller proof.
Only the provider's own dependencies remain. -/
theorem provides (p : Provider calls) (registered : p.Registered net)
    (children : (net.source foreign).Provides p.needs := by intro; trivial) :
    (net.source foreign).Provides p.promise :=
  p.prove _ (Network.source_known registered) children

/-- A parent can rely on this invariant for any successful child call.
The caller supplies the immutable words installed at the target. -/
def Protects (address : Address) (words : List U256) (allow : Address → Prop)
    (P : Stores → Prop) (o : Oracle) : Prop :=
  ∀ (env : Dispatch) (value : U256) (req : Request) (s post : State) (out : List U256),
    allow env.self → (s.account env.self address).immutables = words → P (s.stores env.self) →
    o.respond env ⟨address, value, req⟩ s = .ok (out, post) → P (post.stores env.self)

/-- Turn a law over an entire dispatch table into a guarantee about
calls from any parent, including calls with a gas cap. -/
theorem protects {w : World} {P : Stores → Prop} {allow : Address → Prop}
    (known : w.code addr = some e.contract.respond)
    (law : e.contract.All (Stores.Preserves P fun c =>
      c.self = addr ∧ c.immutables = e.words ∧ (∃ d, c.oracle = w.oracle d) ∧ allow c.caller)) :
    w.Provides (Protects addr e.words allow P) := by
  intro depth env value req s post out allowed words prior ok
  cases depth with
  | zero => contradiction
  | succ d =>
    have same (t : State) (a b : Address) : (t.enter a b).stores b = t.stores a := by
      funext who
      simp only [State.stores, State.account_enter]
    simp only [World.oracle, World.child, World.run, World.lookup, known, State.account_enter] at ok
    split at ok
    · rename_i result after ran
      cases ok
      obtain ⟨m, mem, _, args, v, called⟩ := Contract.respond_ok ran
      rw [same]
      exact law m mem args _ _ v after ⟨rfl, words, ⟨d, rfl⟩, allowed⟩
        (by rw [same]; exact prior) called
    · contradiction

/-- The caller need only name the signature and any child price.
The provider fixes the implementation and destination. -/
structure Method (p : Provider calls) (sig : Sig) (via : Option (Dependency calls) := none)
    extends MethodCost p.endpoint sig via

def method (p : Provider calls) (sig : Sig) (via : Option (Dependency calls) := none) :
    Except String (p.Method sig via) := do
  return ⟨← p.endpoint.methodCost sig via⟩

def Method.dependency (m : p.Method sig via) : Dependency calls :=
  m.toMethodCost.atAddress p.address

end Provider
end Compile
end Omegyu
