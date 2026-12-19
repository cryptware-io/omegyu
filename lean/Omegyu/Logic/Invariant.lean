import Omegyu.Logic.World
import Omegyu.Logic.Handler

/-!
# Invariants at transaction boundaries

State the property on persistent storage, the installed constructor value
and the account's balance. The snapshot clears all other fields. The
constructor establishes the property, each installed entry preserves it
and the balance can change under a separate policy between calls.

With passing controls, letting the empty constructor write storage
broke `Initial.empty`. Accepting one wei in a view broke `Preserves.view`.
Discarding the installed words broke `deploy`. Ignoring the payment
broke `respond`. Keeping pre-call storage on success broke `call`.
-/

namespace Omegyu

/-- The contract state observed between transactions. -/
def State.snapshot (storage : Loc → U256) (words : List U256) (balance : U256) : State :=
  { storage, immutables := words, balance }

namespace Invariant

variable {C : Contract} {ι : Operand} {I : State → Prop} {rely : Address → Oracle → Prop}

/-- Check the installed constructor with arbitrary decoded arguments,
fresh persistent storage and a possibly prefunded account. -/
def Initial (C : Contract) (I : State → Prop) (setup : Address → Oracle → Prop) : Prop :=
  ∀ (args : Values C.ctorParams) (ctx : Context) (s : State)
    (v : C.ctorResult.denote) (post : State),
    setup ctx.self ctx.oracle → s.storage = (fun _ => 0) →
    (Fn.apply C.ctor args).indexed.run ctx s = .ok (v, post) →
    I (.snapshot post.storage (C.ctorResult.encode v) post.balance)

/-- For a constructor that leaves the state unchanged, prove the
invariant just on empty storage. Lean checks the constructor body. -/
theorem Initial.empty {setup : Address → Oracle → Prop}
    (holds : ∀ words balance, I (.snapshot (fun _ => 0) words balance))
    (unchanged : ∀ (args : Values C.ctorParams) (ctx : Context) (s : State),
      ∃ v, (Fn.apply C.ctor args).indexed.run ctx s = .ok (v, s) := by
        intros
        exact ⟨_, rfl⟩) :
    Initial C I setup := by
  intro args ctx s v post _ fresh run
  obtain ⟨_, same⟩ := unchanged args ctx s
  rw [same] at run
  cases run
  rw [fresh]
  exact holds _ _

/-- A handler sees the incoming value already credited. The invariant
before the call refers to the balance before that credit. The installed
words stay fixed even when the handler calls out. -/
def Preserves (I : State → Prop) (rely : Address → Oracle → Prop) (m : Method ι) : Prop :=
  ∀ (args : Values m.params) (ctx : Context) (s : State) (v : m.result.denote)
    (post : State) (prior : U256),
    rely ctx.self ctx.oracle → (m.payable = true ∨ ctx.callvalue = 0) →
    prior.toNat + ctx.callvalue.toNat = s.balance.toNat →
    I (.snapshot s.storage ctx.immutables prior) →
    m.call args ctx s = .ok (v, post) →
    I (.snapshot post.storage ctx.immutables post.balance)

/-- A view accepts no value and cannot change the account. -/
theorem Preserves.view {m : Method ι} (view : m.mutability = .view) :
    Preserves I rely m := by
  intro args ctx s v post prior _ accepts paid holds ok
  have zero : ctx.callvalue = 0 := accepts.resolve_left (by simp [Method.payable, view])
  have same : prior = s.balance := BitVec.eq_of_toNat_eq (by simpa [zero] using paid)
  rw [m.view_state view ok, ← same]
  exact holds

/-- Generate one proof obligation per installed entry. Discharge views
using the checked mutability and effect of the installed method. -/
macro "invariant_entries" : tactic => `(tactic|
  (unfold Contract.All
   apply Every.mem
   repeat' first
     | refine And.intro ?_ ?_
     | exact True.intro
     | apply Invariant.Preserves.view; rfl))

/-- By default anyone can send extra ether without executing a handler. -/
abbrev donations (a b : U256) : Prop := a.toNat ≤ b.toNat

end Invariant

/-- A certificate for the complete dispatch table. State the external
call assumptions separately for runtime and construction. Use
`adjust := Eq` for a property that depends on an unchanged balance
outside the handler. The deployment and each step must justify it. -/
structure Invariant (C : Contract) (I : State → Prop)
    (rely : Address → Oracle → Prop := fun _ _ => True)
    (setup : Address → Oracle → Prop := fun _ _ => True)
    (adjust : U256 → U256 → Prop := Invariant.donations) : Prop where
  initial : Invariant.Initial C I setup
  credit : ∀ storage words a b, adjust a b →
    I (.snapshot storage words a) → I (.snapshot storage words b)
  entries : C.All (Invariant.Preserves I rely)

namespace Invariant

variable {C : Contract} {I : State → Prop} {rely setup : Address → Oracle → Prop}
  {adjust : U256 → U256 → Prop} {ctx : Context} {s post : State}
  (cert : Invariant C I rely setup adjust)

include cert

/-- Any accepted constructor input establishes the invariant, including
when the deployment address already holds ether. -/
theorem deploy {data : ByteArray} (trusted : setup ctx.self ctx.oracle)
    (fresh : s.storage = fun _ => 0) (ok : C.deploy ctx data s = .ok post) :
    I (.snapshot post.storage post.immutables post.balance) := by
  simp only [Contract.deploy] at ok
  split at ok
  · cases ok
  split at ok
  case h_2 => cases ok
  rename_i args _
  obtain ⟨⟨v, after⟩, run, done⟩ := (Except.bind_eq_ok ..).mp ok
  cases done
  exact cert.initial args {ctx with input := .empty} s v after trusted fresh run

/-- Every successful request, including a raw call or a payment with
empty calldata, executes a covered entry. -/
theorem respond {req : Request} {out : List U256} {prior : U256}
    (trusted : rely ctx.self ctx.oracle)
    (paid : prior.toNat + ctx.callvalue.toNat = s.balance.toNat)
    (holds : I (.snapshot s.storage ctx.immutables prior))
    (ok : C.respond req ctx s = .ok (out, post)) :
    I (.snapshot post.storage ctx.immutables post.balance) := by
  obtain ⟨m, mem, accepts, args, v, run⟩ := Contract.respond_ok ok
  exact cert.entries m mem args {ctx with input := req.data} s v post prior
    trusted accepts paid holds run

/-- The property holds after executing the dispatcher's actual calldata. -/
theorem call {data out : ByteArray} {prior : U256} (trusted : rely ctx.self ctx.oracle)
    (paid : prior.toNat + ctx.callvalue.toNat = s.balance.toNat)
    (holds : I (.snapshot s.storage ctx.immutables prior))
    (ok : C.call ctx data s = .ok (out, post)) :
    I (.snapshot post.storage ctx.immutables post.balance) := by
  let req := Request.raw data.data.toList
  have eq : req.data = data := by simp [req, Request.data]
  rw [← eq, C.call_respond req ctx s (by intros; contradiction)] at ok
  cases run : C.respond req ctx s with
  | error f => simp [run, Except.map] at ok
  | ok result =>
    simp only [run, Except.map, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨_, rfl⟩ := ok
    exact cert.respond trusted paid holds run

end Invariant
end Omegyu
