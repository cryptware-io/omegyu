import Omegyu.Lang.World
import Omegyu.Logic.Frame
import Omegyu.Logic.Index
import Omegyu.Logic.Policy

/-!
# What the world does to an account

Storage belongs to the account whose frame is active. A call changes
frames. Delegation changes the code and keeps the frame. To preserve a
property of account `a`, `World.oracle_keepsAccount` requires ordinary
entry points to preserve it, including callbacks into `a`. Delegated
code running outside `a` must also preserve it. Delegation within `a`
is the responsibility of the entry point that authorizes it.

The property is of the account as any frame sees it, `s.account self a`:
the frame law's `Oracle.Keeps` is the case of calls made from `a` itself,
which is all it can be, since another contract's frame has its own lock.

A contract at another address keeps every property of the account that
does not read its ether, whatever its code (`Contract.respond_keeps_other`):
its statements write only the account they run in, and a payment credits
another account's ether and changes nothing else of it.  The contract at the
address keeps a property when every way into it does
(`Contract.respond_keeps_own`).  So a world of contracts keeps, for the
calls of a contract, whatever every way into the contract keeps
(`World.oracle_keeps`).

The world must be one of contracts (`World.Contracts`), as deployment
builds it (`Chain.deploy_contracts`): a `Behaviour` is any Lean function,
and one that returns the state with another account's transient storage
cleared releases that account's lock.

Mutations the proofs reject, each tried as a well-typed change:

* `World.run_keeps` and `oracle_keepsAccount` asking their premise only of
  the code at addresses other than `a`: `run_keeps` fails at a call into
  `a`, whose own code may break the property.
* `World.oracle` answering with the callee's state without entering the
  caller's frame again (`Omegyu/Lang/World.lean`): `oracle_keepsAccount`
  fails, the caller then seeing the callee's account as its own.
* `Stable.other` without `ether`: its payment case fails, a payment to the
  account crediting it; "the account holds no ether" is broken by any
  contract that pays it.
* `Contract.respond_keeps` asking its premise of `C.methods` only: it
  fails, ether sent alone running the receiver.
* Entering the target's account on delegation breaks the delegated
  case of `oracle_keepsAccount`.
* Returning success for every raw request without entering a handler
  breaks the raw case of `Contract.respond_ok`.
* Clearing all other accounts after construction broke `construct_keeps`.
* Ignoring a direct installation at the destination broke `create_keeps`.
* Returning a fresh state from the oracle on creation broke
  `oracle_keepsAccount`.
* Substituting an arbitrary rejecting behaviour for the registered
  runtime broke `Contracts.lookup`. All four controls passed.
* Allowing one wei instead of zero broke `accepts_value`. Excluding
  the receiver broke `respond_ok`. Both controls passed.
-/

namespace Omegyu

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (ok : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b :=
  (Except.bind_eq_ok x f b).mp ok

/-- Without source code or an image catalogue, the external read
provider answers every raw read, even for accounts with creation history. -/
theorem World.inspect_external (inner : Oracle)
    (provider : Dispatch → Address → List UInt8 → State → Bool × List UInt8) :
    ({ staticCall := provider } : World).inspect inner = provider := by
  funext env target input s
  have absent : ({ staticCall := provider } : World).lookup target
      (s.account env.self target) = none := by
    simp only [World.lookup]
    cases (s.account env.self target).created <;> rfl
  simp only [World.inspect, absent]

namespace State

/-- An account is the same seen from a frame and from the frame of a call
the frame makes. -/
@[simp] theorem account_enter (s : State) (self target a : Address) :
    (s.enter self target).account target a = s.account self a := by
  by_cases same : a = target
  · subst same
    simp [enter, account]
  · simp [enter, account, same]

/-- A contract's own account is the state's. -/
@[simp] theorem account_self (s : State) (a : Address) : s.account a a = s.toAccount := by
  simp [account]

end State

/-- A property of states that no write, event, record or payment breaks:
no step of a contract's own code, only the world. -/
structure Stable (I : State → Prop) : Prop where
  write : ∀ {s : State} (r : Region) (root : String) (keys : List Step) (τ : Ty) (v : τ.denote),
    I s → I (s.write r root keys τ v)
  log : ∀ {s : State} (e : Emitted), I s → I (s.log e)
  record : ∀ {s : State} (i : CallRecord), I s → I (s.record i)
  pay : ∀ {s paid : State} (self to : Address) (amount : U256),
    s.pay self to amount = .ok paid → I s → I paid

/-- A stable property is framed by every root. -/
theorem Stable.framed {I : State → Prop} (stable : Stable I) (region : Region) (name : String) :
    Framed region name I where
  write r root keys τ v _ holds := stable.write r root keys τ v holds
  log := stable.log
  record := stable.record
  pay := stable.pay

/-- A property of another account than the frame's that does not read the
account's ether is stable: code writes its own account, and a payment
credits the other account ether only. -/
theorem Stable.other {self a : Address} (other : self ≠ a) {Q : Account → Prop}
    (ether : ∀ (acc : Account) (b : U256), Q acc → Q { acc with balance := b }) :
    Stable fun s => Q (s.account self a) where
  write r root keys τ v holds := by
    cases r <;> simpa [State.write, State.account, Ne.symm other] using holds
  log e holds := by simpa [State.log, State.account, Ne.symm other] using holds
  record i holds := by simpa [State.record, State.account, Ne.symm other] using holds
  pay {s paid} self' to amount ok holds := by
    simp only [State.account, Ne.symm other, ↓reduceIte] at holds ⊢
    unfold State.pay at ok
    split at ok
    · cases ok
      exact holds
    split at ok
    · cases ok
    split at ok
    · cases ok
      exact holds
    cases ok
    by_cases here : a = to
    · simpa [here] using ether _ ((s.others a).balance + amount) holds
    · simpa [here] using holds

namespace Stmt

/-- Code keeps a stable property in a world that keeps it for the calls the
code makes. -/
theorem keeps_stable {I : State → Prop} (stable : Stable I) {c : Context}
    (keeps : c.oracle.Keeps c.self I)
    (delegates : ∀ gas target data s after, I s →
      c.oracle.delegate ⟨c.toEnv, gas⟩ target data s = .ok after → I after)
    (creates : ∀ req s, I s → I (c.oracle.create c.toEnv req s).2)
    {ι : Operand} {τ : Ty} (st : Stmt Ty.denote ι τ) :
    ∀ (s : State) (v : τ.denote) (s' : State), I s → st.run c s = .ok (v, s') → I s' := by
  induction st with
  | ret e =>
    intro s v s' holds ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact holds
  | bind x k first rest =>
    intro s v s' holds ok
    obtain ⟨⟨x₁, s₁⟩, step, ok⟩ := bind_ok ok
    exact rest x₁ s₁ v s' (first s x₁ s₁ holds step) ok
  | ite b t e onTrue onFalse =>
    intro s v s' holds ok
    obtain ⟨flag, _, ok⟩ := bind_ok ok
    cases flag
    · exact onFalse s v s' holds ok
    · exact onTrue s v s' holds ok
  | load r =>
    intro s v s' holds ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact holds
  | store r e =>
    intro s v s' holds ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact stable.write _ _ _ _ _ holds
  | revert e xs =>
    intro s v s' holds ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
  | panic code =>
    intro s v s' holds ok
    cases ok
  | emit e xs =>
    intro s v s' holds ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact stable.log _ holds
  | loop n init body step =>
    intro s v s' holds ok
    obtain ⟨count, _, ok⟩ := bind_ok ok
    obtain ⟨start, _, ok⟩ := bind_ok ok
    exact (iterate_frame (f := fun i p => (body (BitVec.ofNat 256 i) p.1).run c p.2)
      (f' := fun i p => (body (BitVec.ofNat 256 i) p.1).run c p.2) (fun _ _ _ _ => rfl)
      (fun i acc s acc' s' holds ok => step (BitVec.ofNat 256 i) acc s acc' s' holds ok)
      count.toNat 0 start s holds).2 v s' ok
  | call target sig ether xs gas =>
    intro s v s' holds ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨made, paid, ok⟩ := bind_ok ok
    obtain ⟨⟨out, after⟩, answered, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    split
    · exact holds
    · exact keeps ⟨c.toEnv, gas⟩ _ out made after rfl
        ((stable.framed .persistent "").calling paid holds) answered
  | staticCall xs _ =>
    intro s v s' holds ok
    obtain ⟨⟨_, _, _⟩, _, ok⟩ := bind_ok ok
    cases ok
    exact holds
  | rawCall xs gas =>
    intro s v s' holds ok
    obtain ⟨⟨to, sent, data, _⟩, _, ok⟩ := bind_ok ok
    simp only [pure, Except.pure, rawResult] at ok
    split at ok
    · cases ok; exact holds
    rename_i made paid
    split at ok
    · cases ok; exact holds
    rename_i out after answered
    cases ok
    exact keeps ⟨c.toEnv, gas⟩ _ out made _ rfl
      ((stable.framed .persistent "").calling paid holds) answered
  | delegateCall xs gas =>
    intro s v s' holds ok
    obtain ⟨⟨to, data, _⟩, _, ok⟩ := bind_ok ok
    simp only [pure, Except.pure, delegateResult] at ok
    split at ok
    · cases ok; exact holds
    rename_i after answered
    cases ok
    exact delegates gas to data _ _ (stable.record _ holds) answered
  | create xs | create2 xs =>
    intro s v s' holds ok
    obtain ⟨vs, _, ok⟩ := bind_ok ok
    simp only [createResult] at ok
    split at ok
    · cases ok
    rw [← show _ = s' from congrArg Prod.snd (Except.ok.inj ok)]
    exact creates _ _ (stable.record _ holds)
  | transfer target amount gas status =>
    intro s v s' holds ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    refine CallStatus.keeps holds ?_ ok
    intro out answer
    obtain ⟨made, paid, answered⟩ := bind_ok answer
    exact keeps ⟨c.toEnv, gas⟩ _ out made _ rfl
      ((stable.framed .persistent "").calling paid holds) answered
  | immutable | calldata =>
    intro s v s' holds ok
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at ok
    exact ok.2 ▸ holds
  | balance account | hasCode account =>
    intro s v s' holds ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact holds

end Stmt

namespace Method

variable {ι : Operand}

/-- The method keeps a property of the state in every world that keeps it
for the calls the method makes. -/
def Keeps (m : Method ι) (I : State → Prop) : Prop :=
  ∀ (args : Values m.params) (c : Context) (s : State) (v : m.result.denote) (s' : State),
    c.oracle.Keeps c.self I → I s → m.call args c s = .ok (v, s') → I s'

/-- A view keeps every property: it ends in the state it started from. -/
theorem keeps_view {I : State → Prop} (m : Method ι) (view : m.mutability = .view) :
    m.Keeps I := by
  intro _ _ _ _ _ _ holds ok
  rw [m.view_state view ok]
  exact holds

/-- A method that writes no place of a root keeps a property framed by
that root. -/
theorem keeps_avoids {region : Region} {name : String} {I : State → Prop}
    (framed : Framed region name I) (m : Method ι)
    (avoids : Fn.All (Stmt.Avoids region name) (m.body (V := Ty.denote))) : m.Keeps I :=
  fun args c s v s' keeps holds ok =>
    ((avoids.apply args).frame framed c keeps (o' := c.oracle)
      ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, rfl⟩ s
      holds).2 v s' (Stmt.indexed_ok (Fn.apply m.body args) ok)

end Method

namespace Oracle

/-- The world keeps a property of the account at an address: a call
answered from a state in which that account has the property, as the
caller sees the accounts, ends in one in which it has it, whoever calls. -/
structure KeepsAccount (o : Oracle) (a : Address) (Q : Account → Prop) : Prop where
  calls : ∀ (env : Dispatch) (asked : Interaction) (out : List U256) (s s' : State),
    Q (s.account env.self a) → o.respond env asked s = .ok (out, s') →
      Q (s'.account env.self a)
  /-- Only a foreign frame's delegation is external to the account.
  Delegation by the account itself needs its own implementation law. -/
  delegates : ∀ (env : Dispatch) target data (s s' : State), env.self ≠ a →
    Q (s.account env.self a) → o.delegate env target data s = .ok s' →
      Q (s'.account env.self a)
  /-- A foreign constructor can call back into the protected account. -/
  creates : ∀ (env : Env) req (s : State), env.self ≠ a →
    Q (s.account env.self a) → Q ((o.create env req s).2.account env.self a)

/-- A world that keeps a property of an account keeps it, as a property of
the state, for the calls of every contract. -/
theorem KeepsAccount.keeps {o : Oracle} {a : Address} {Q : Account → Prop}
    (kept : o.KeepsAccount a Q) (self : Address) : o.Keeps self fun s => Q (s.account self a) := by
  intro env asked out s s' at_ holds ok
  subst at_
  exact kept.calls env asked out s s' holds ok

end Oracle

/-- The code at `self` keeps a property of the account at `a` in every
world that keeps it. -/
def Behaviour.KeepsAccount (b : Behaviour) (self a : Address) (Q : Account → Prop) : Prop :=
  ∀ (request : Request) (c : Context) (s : State) (out : List U256) (s' : State),
    c.self = self → c.oracle.KeepsAccount a Q → Q (s.account self a) →
      b false .plain request c s = .ok (out, s') → Q (s'.account self a)

namespace Contract

private theorem accepts_value {ι : Operand} {m : Method ι} {value : U256}
    (paid : ¬(!m.payable && value ≠ 0) = true) : m.payable = true ∨ value = 0 := by
  by_cases h : m.payable = true
  · exact .inl h
  · exact .inr (by simpa [Bool.eq_false_iff.mpr h] using paid)

private theorem accept_entry {C : Contract} {c : Context} {s s' : State}
    {out : List U256} (ok : (C.accept c s).map (fun s' => ([], s')) = .ok (out, s')) :
    ∃ m ∈ C.entries, (m.payable = true ∨ c.callvalue = 0) ∧
      ∃ (args : Values m.params) (v : m.result.denote),
        m.call args {c with input := .empty} s = .ok (v, s') := by
  simp only [accept] at ok
  split at ok
  · cases ok
  rename_i r has
  cases called : r.method.call () {c with input := .empty} s with
  | error failure => simp [called, Except.map] at ok
  | ok result =>
    simp only [called, Except.map, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨_, rfl⟩ := ok
    exact ⟨r.method, by simp [entries, entered, has], .inl rfl, (), result.1, called⟩

/-- What a contract answers is what one of the ways into it did. -/
theorem respond_ok {C : Contract} {request : Request} {c : Context} {s s' : State}
    {out : List U256} (ok : C.respond false .plain request c s = .ok (out, s')) :
    ∃ m ∈ C.entries, (m.payable = true ∨ c.callvalue = 0) ∧
      ∃ (args : Values m.params) (v : m.result.denote),
        m.call args {c with input := request.data} s = .ok (v, s') := by
  cases request with
  | method sig words =>
    simp only [respond, answer] at ok
    split at ok
    · cases ok
    rename_i m found
    split at ok
    · cases ok
    rename_i paid
    split at ok
    · cases ok
    split at ok
    · cases ok
    rename_i values _
    split at ok
    · rename_i v _ called
      cases ok
      exact ⟨m, List.mem_append_left _ (List.mem_of_find?_eq_some found),
        accepts_value paid, values, v, called⟩
    · cases ok
  | ether =>
    exact accept_entry (by simpa only [respond] using ok)
  | raw data =>
    simp only [respond, dispatch] at ok
    split at ok
    · rename_i empty
      have eq : (Request.raw data).data = .empty :=
        ByteArray.ext (Array.eq_empty_of_size_eq_zero empty)
      rw [eq]
      apply accept_entry
      cases ha : C.accept c s <;> simp [ha, bind, Except.bind, pure, Except.pure, Except.map] at ok ⊢
      exact ok
    split at ok
    · cases ok
    split at ok
    case h_2 => cases ok
    rename_i m found
    split at ok
    · cases ok
    rename_i paid
    split at ok
    case h_2 => cases ok
    rename_i args _
    obtain ⟨⟨v, after⟩, called, ok⟩ := bind_ok ok
    cases ok
    exact ⟨m, List.mem_append_left _ (List.mem_of_find?_eq_some found),
      accepts_value paid, args, v, called⟩

/-- A contract keeps a property of an account when every way into it does,
as a property of the state of its frame. -/
theorem respond_keeps (C : Contract) {self a : Address} {Q : Account → Prop}
    (entries : C.All fun m => m.Keeps fun s => Q (s.account self a)) :
    Behaviour.KeepsAccount C.respond self a Q := by
  intro request c s out s' at_ world holds ok
  obtain ⟨m, entry, _, args, v, called⟩ := respond_ok ok
  subst at_
  exact entries m entry args {c with input := request.data} s v s' (world.keeps c.self) holds called

/-- A contract keeps every property of another account that does not read
its ether, whatever its code. -/
theorem respond_keeps_other (C : Contract) {self a : Address} (other : self ≠ a)
    {Q : Account → Prop}
    (ether : ∀ (acc : Account) (b : U256), Q acc → Q { acc with balance := b }) :
    Behaviour.KeepsAccount C.respond self a Q := by
  intro request c s out s' at_ world holds ok
  obtain ⟨m, _, _, args, v, called⟩ := respond_ok ok
  subst self
  exact Stmt.keeps_stable (c := {c with input := request.data}) (Stable.other other ether)
    (world.keeps c.self)
    (fun gas t data x y => world.delegates ⟨c.toEnv, gas⟩ t data x y other)
    (world.creates c.toEnv · · other) (Fn.apply m.body args).indexed s v s' holds called

/-- A contract keeps a property of its own account when every way into it
keeps it. -/
theorem respond_keeps_own (C : Contract) {a : Address} {Q : Account → Prop}
    (entries : C.All fun m => m.Keeps fun s => Q s.toAccount) :
    Behaviour.KeepsAccount C.respond a a Q :=
  C.respond_keeps (by simpa only [State.account_self] using entries)

end Contract

namespace World

/-- An account keeps a property of the account at `a` when the code of
every account does: an account without code takes ether alone and changes
nothing. -/
theorem run_keeps {budget : Option Nat} {w : World} {a : Address} {Q : Account → Prop}
    (target self : Address)
    (code : ∀ acc b, (target = a → Q acc) → w.lookup target acc = some b →
      Behaviour.KeepsAccount b self a Q) :
    Behaviour.KeepsAccount (fun static schedule req c s => w.run target req c s budget static schedule) self a Q := by
  intro request c s out s' at_ world holds ok
  cases found : w.lookup target (s.account c.self target) with
  | some b =>
    simp only [run, found] at ok
    exact code _ b (by rintro rfl; rwa [at_]) found request
      { c with immutables := (s.account c.self target).immutables } s out s' at_ world holds ok
  | none =>
    cases request with
    | ether | raw _ =>
      simp only [run, found] at ok
      split at ok <;> cases ok
      exact holds
    | method _ _ => simp [run, found] at ok

/-- A constructor writes only its own account. Calls and delegation
from that frame preserve the protected account by the depth induction. -/
theorem construct_keeps {w : World} {a : Address} {Q : Account → Prop}
    (ether : ∀ (acc : Account) (b : U256), Q acc → Q { acc with balance := b })
    {ctx : Context} (other : ctx.self ≠ a) (kept : ctx.oracle.KeepsAccount a Q)
    {init : ByteArray} {s after : State} (holds : Q (s.account ctx.self a))
    (ran : w.construct ctx init s = .ok after) : Q (after.account ctx.self a) := by
  unfold construct at ran
  split at ran
  · cases ran; exact holds
  split at ran
  · cases ran
  rename_i image _
  obtain ⟨C, args, deploy, _⟩ := image.contract
  obtain ⟨result, ok, done⟩ := bind_ok ran
  cases done
  rw [deploy] at ok
  simp only [Contract.deploy, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  split at ok
  case h_2 => cases ok
  rename_i vs _
  split at ok
  · cases ok
  rename_i pair bodyRun
  cases ok
  have post := Stmt.keeps_stable (c := {ctx with input := .empty}) (Stable.other other ether)
    (kept.keeps ctx.self)
    (fun gas t data x y => kept.delegates ⟨ctx.toEnv, gas⟩ t data x y other)
    (kept.creates ctx.toEnv · · other) (Fn.apply C.ctor vs).indexed s pair.1 pair.2 holds bodyRun
  simpa only [Contract.finish, State.account, Ne.symm other, ↓reduceIte] using post

/-- Occupied accounts cannot be replaced, even if the contract trying
to create at the account has enough ether. -/
theorem create_keeps {w : World} {a : Address} {Q : Account → Prop}
    (ether : ∀ (acc : Account) (b : U256), Q acc → Q { acc with balance := b })
    (occupied : ∀ acc, Q acc →
      ((w.code a).isSome || acc.nonce != 0 || acc.created.isSome) = true)
    {inner : Oracle} (kept : inner.KeepsAccount a Q)
    (env : Env) (req : CreationRequest) (s : State) (other : env.self ≠ a)
    (holds : Q (s.account env.self a)) :
    Q ((w.create inner env req s).2.account env.self a) := by
  unfold create
  split
  · exact holds
  dsimp only
  split
  · simpa only [State.account, Ne.symm other, ↓reduceIte] using holds
  rename_i free
  let target := req.target env.self s.nonce
  have ne : target ≠ a := by
    intro eq
    apply free
    unfold target at eq
    rw [eq]
    exact occupied _ holds
  split
  · simpa only [State.account, Ne.symm other, ↓reduceIte] using holds
  rename_i after ran
  rw [State.account_enter]
  refine construct_keeps ether (ctx := { env with
    self := target, caller := env.self, callvalue := req.value, oracle := inner }) ne kept ?_ ran
  simpa only [initial, State.account, Ne.symm ne, Ne.symm other, ↓reduceIte] using holds

/-- The world keeps a property of the account at `a`, to every depth of
calls, when the code of every account keeps it. -/
theorem oracle_keepsAccount (w : World) {a : Address} {Q : Account → Prop}
    (ether : ∀ (acc : Account) (b : U256), Q acc → Q { acc with balance := b })
    (occupied : ∀ acc, Q acc →
      ((w.code a).isSome || acc.nonce != 0 || acc.created.isSome) = true)
    (code : ∀ x acc b, (x = a → Q acc) → w.lookup x acc = some b → Behaviour.KeepsAccount b x a Q)
    (foreign : ∀ x acc b, w.lookup x acc = some b → ∀ self, self ≠ a →
      Behaviour.KeepsAccount b self a Q) :
    ∀ depth, (w.oracle depth).KeepsAccount a Q
  | 0 => by
    constructor
    · intro _ _ _ _ _ _ ok; cases ok
    · intro _ _ _ _ _ _ _ ok; cases ok
    · intro _ _ _ _ holds; exact holds
  | depth + 1 => by
    have ih := oracle_keepsAccount w ether occupied code foreign depth
    constructor
    · intro env asked out s s' holds ok
      simp only [oracle, child, Option.map, Option.or] at ok
      split at ok
      · rename_i _ _ after ran
        cases ok
        rw [State.account_enter]
        refine run_keeps asked.target asked.target (code asked.target)
          asked.request _ _ _ after rfl ih ?_ ran
        rw [State.account_enter]
        exact holds
      · cases ok
    · intro env target data s after other holds ok
      simp only [oracle, child, Option.map, Option.or, Except.map] at ok
      split at ok
      · cases ok
      · rename_i pair ran
        cases ok
        exact run_keeps target env.self (fun acc b _ found =>
          foreign target acc b found env.self other)
          (.raw data) _ s pair.1 pair.2 rfl ih holds ran
    · exact create_keeps ether occupied ih

/-- Every account of the world with code runs a contract. -/
def Contracts (w : World) : Prop := ∀ x b, w.code x = some b → ∃ C : Contract, b = C.respond

theorem contracts_empty : ({} : World).Contracts := fun _ _ found => nomatch found

theorem Contracts.install {w : World} (contracts : w.Contracts) (a : Address) (C : Contract) :
    (w.install a C.respond).Contracts := by
  intro x b found
  simp only [World.install] at found
  split at found
  · cases found
    exact ⟨C, rfl⟩
  · exact contracts x b found

/-- Runtime lookup returns a DSL behaviour for either installation path. -/
theorem Contracts.lookup {w : World} (contracts : w.Contracts) {x : Address} {acc : Account}
    {b : Behaviour} (found : w.lookup x acc = some b) :
    (∃ C : Contract, b = C.respond) ∨
      (∃ (ι : Operand) (body : Stmt Ty.denote ι .unit), b = Behaviour.fallback body) := by
  unfold World.lookup at found
  split at found
  · rename_i h
    cases found
    exact .inl (contracts x _ h)
  · cases h : acc.created.bind w.image with
    | none => simp only [h, Option.map] at found; cases found
    | some image =>
      simp only [h, Option.map] at found
      cases found
      obtain ⟨C, _, _, run⟩ := image.contract
      exact run.imp (fun eq => ⟨C, eq⟩) fun ⟨body, eq⟩ => ⟨_, body, eq⟩

theorem Contracts.foreign {w : World} (contracts : w.Contracts) {x self a : Address}
    {acc : Account} {b : Behaviour} (found : w.lookup x acc = some b) (other : self ≠ a)
    {Q : Account → Prop} (ether : ∀ (acc : Account) (v : U256), Q acc → Q { acc with balance := v }) :
    Behaviour.KeepsAccount b self a Q := by
  rcases contracts.lookup found with ⟨C, rfl⟩ | ⟨ι, body, rfl⟩
  · exact C.respond_keeps_other other ether
  intro request c s out s' at_ world holds ok
  subst self
  simp only [Behaviour.fallback, Schedule.resume] at ok
  cases h : body.run { c with input := request.data } s with
  | error => rw [h] at ok; contradiction
  | ok result =>
    rw [h] at ok
    cases ok
    exact Stmt.keeps_stable (c := {c with input := request.data}) (Stable.other other ether)
      (world.keeps c.self)
      (fun gas t data x y => world.delegates ⟨c.toEnv, gas⟩ t data x y other)
      (world.creates c.toEnv · · other) body s result.1 result.2 holds h

/-- In a world of contracts, the world keeps a property of a contract's
account for the calls the contract makes, when every way into the contract
keeps it and the property does not read the account's ether. -/
theorem oracle_keeps (w : World) (contracts : w.Contracts) {a : Address} {C : Contract}
    (installed : w.code a = some C.respond) {Q : Account → Prop}
    (ether : ∀ (acc : Account) (b : U256), Q acc → Q { acc with balance := b })
    (entries : C.All fun m => m.Keeps fun s => Q s.toAccount) (depth : Nat) :
    (w.oracle depth).Keeps a fun s => Q s.toAccount := by
  have occupied : ∀ acc, Q acc →
      ((w.code a).isSome || acc.nonce != 0 || acc.created.isSome) = true := by
    intro acc _
    simp [installed]
  have code : ∀ x acc b, (x = a → Q acc) → w.lookup x acc = some b →
      Behaviour.KeepsAccount b x a Q := by
    intro x acc b _ found
    by_cases here : x = a
    · subst x
      simp only [lookup, installed, Option.some.injEq] at found
      subst b
      exact C.respond_keeps_own entries
    · exact contracts.foreign found here ether
  have foreign : ∀ x acc b, w.lookup x acc = some b → ∀ self, self ≠ a →
      Behaviour.KeepsAccount b self a Q := by
    intro x acc b found self other
    exact contracts.foreign found other ether
  simpa only [State.account_self] using
    (oracle_keepsAccount w ether occupied code foreign depth).keeps a

end World

namespace Chain

/-- A deployment installs a contract. -/
theorem deploy_contracts {ch ch' : Chain} {C : Contract} {address sender : Address}
    {args : Values C.ctorParams} {value : U256} {tx : Evm.Transaction} (contracts : ch.world.Contracts)
    (ok : ch.deploy C address sender args value tx = .ok ch') : ch'.world.Contracts := by
  unfold deploy at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
    exact contracts.install address C
  · cases ok

/-- A transaction leaves the catalogue and direct installations fixed.
Newly created contracts are recorded in the resulting accounts. -/
theorem transact_world {ch ch' : Chain} {sender target : Address} {request : Request}
    {value : U256} {tx : Evm.Transaction} {out : List U256}
    (ok : ch.transact sender target request value tx = .ok (out, ch')) : ch'.world = ch.world := by
  unfold transact at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
    rfl
  · cases ok

end Chain
end Omegyu
