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

With passing controls, discarding constructor writes or calldata broke
`deploy_entry` and `call_entry`. Switching accounts broke both store
projections. Allowing writes broke `Stores.Preserves.view`. Checking
permissions on stale input broke `Stores.Preserves.call`.
-/

namespace Omegyu

/-- Recover the decoded constructor arguments, execution and installed
immutable data from a successful creation. -/
theorem Contract.deploy_entry {C : Contract} {ctx : Context} {s post : State} {data : ByteArray}
    (ok : C.deploy ctx data s = .ok post) :
    ∃ (args : Values C.ctorParams) (v : C.ctorResult.denote) (after : State),
      Values.read C.ctorParams data 0 = some args ∧
      (Fn.apply C.ctor args).indexed.run {ctx with input := .empty} s = .ok (v, after) ∧
      post = C.finish v after := by
  simp only [Contract.deploy] at ok
  split at ok
  · cases ok
  split at ok
  case h_2 => cases ok
  rename_i args read
  obtain ⟨⟨v, after⟩, run, done⟩ := (Except.bind_eq_ok ..).mp ok
  cases done
  exact ⟨args, v, after, read, run, rfl⟩

/-- A successful byte call ran one installed entry, with the original
calldata and the decoded arguments, including receiver dispatch. -/
theorem Contract.call_entry {C : Contract} {ctx : Context} {s post : State} {data out : ByteArray}
    (ok : C.call ctx data s = .ok (out, post)) :
    ∃ m ∈ C.entries, (m.payable = true ∨ ctx.callvalue = 0) ∧
      ∃ (args : Values m.params) (v : m.result.denote),
        m.call args { ctx with input := data } s = .ok (v, post) := by
  let req := Request.raw data.data.toList
  have eq : req.data = data := by simp [req, Request.data]
  rw [← eq, C.call_respond req ctx s (by intros; contradiction)] at ok
  cases run : C.respond false .plain req ctx s with
  | error f => simp [run, Except.map] at ok
  | ok result =>
    simp only [run, Except.map, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨_, rfl⟩ := ok
    have result := Contract.respond_ok run
    rw [eq] at result
    exact result

/-- All persistent fields, indexed by the account that owns them. -/
abbrev Stores := Address → Loc → U256

def State.stores (s : State) (self : Address) : Stores :=
  fun a => (s.account self a).storage

@[simp] theorem State.stores_self (s : State) (a : Address) : s.stores a a = s.storage :=
  congrArg Account.storage (s.account_self a)

theorem State.stores_other {self a : Address} (s : State) (ne : a ≠ self) :
    s.stores self a = (s.others a).storage := by simp [stores, account, ne]

/-- A law about several accounts. The caller chooses the entry conditions
and the property. The postcondition sees the effects of every child. -/
def Stores.Preserves {ι : Operand} (P : Stores → Prop) (allow : Context → Prop) (m : Method ι) : Prop :=
  ∀ (args : Values m.params) (c : Context) (s : State) (v : m.result.denote) (post : State),
    allow c → P (s.stores c.self) → m.call args c s = .ok (v, post) → P (post.stores c.self)

theorem Stores.Preserves.view {ι : Operand} {m : Method ι} {P : Stores → Prop}
    {allow : Context → Prop} (view : m.mutability = .view) : Preserves P allow m := by
  intro args c s v post _ prior ok
  rw [m.view_state view ok]
  exact prior

theorem Stores.Preserves.call {P : Stores → Prop} {allow : Context → Prop} {C : Contract}
    {ctx : Context} {s post : State} {data out : ByteArray}
    (all : C.All (Preserves P allow)) (allowed : allow { ctx with input := data })
    (prior : P (s.stores ctx.self)) (ok : C.call ctx data s = .ok (out, post)) :
    P (post.stores ctx.self) := by
  obtain ⟨m, installed, _, args, v, ran⟩ := Contract.call_entry ok
  exact all m installed args {ctx with input := data} s v post allowed prior ran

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
  obtain ⟨args, v, after, _, run, rfl⟩ := Contract.deploy_entry ok
  exact cert.initial args {ctx with input := .empty} s v after trusted fresh run

/-- Every successful request, including a raw call or a payment with
empty calldata, executes a covered entry. -/
theorem respond {req : Request} {out : List U256} {prior : U256}
    (trusted : rely ctx.self ctx.oracle)
    (paid : prior.toNat + ctx.callvalue.toNat = s.balance.toNat)
    (holds : I (.snapshot s.storage ctx.immutables prior))
    (ok : C.respond false .plain req ctx s = .ok (out, post)) :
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
  obtain ⟨m, installed, accepts, args, v, ran⟩ := Contract.call_entry ok
  exact cert.entries m installed args {ctx with input := data} s v post prior trusted accepts paid holds ran

end Invariant
end Omegyu
