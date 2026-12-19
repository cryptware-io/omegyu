import Omegyu.Std.Security.AccessManaged
import Omegyu.Logic.Abi
import Omegyu.Logic.Check
import Omegyu.Logic.Derive
import Omegyu.Logic.Ownership

/-!
# Managed authority and delayed execution

The manager's answers and enforcement of its schedule are external premises.
`authorized` checks the actual selector, caller, address, and full payload
and requires an accepted consumption before any delayed write. `permits`
also characterizes failures and `unavailable` covers rejected reads.

With passing controls, isolated mutations were rejected as follows.

* Skipping the code check, recording the caller or logging the wrong
  authority broke `initialized`. Reversing sender equality broke `rotated`.
* Returning the caller and flipping the flag broke `observations`. Using
  the authority getter's selector for the callback broke `probe`.
* Swapping caller and target, asking this contract instead of the manager,
  changing the consumer identity, reversing either permission condition
  and skipping the flag write broke `permits`. Changing the query also
  broke `unavailable`.
* Bypassing protection broke `entry` and omitting the mapping broke
  `routes`. Removing the initialization permission or making the transient
  reservation shareable broke `reservations`.
* Returning the unguarded handler for restricted writes broke `classified`.
* On 2026-12-19, in a copy of the module beside an unchanged copy that
  passed: validating the authority after the part's constructor broke
  `setup_managed`. Dropping the authority's cell broke `managed_parts`.
-/

namespace Omegyu.Std.AccessManaged

open Dsl Internal

variable {ι : Operand} (c : Context) (s : State)

def current (s : State) : Address := s.get manager.place

def active (s : State) : Bool := s.get consuming.place

def query (c : Context) (s : State) (id : BitVec 32) : Interaction :=
  let sig := IAccessManager.canCall.sig
  ⟨current s, 0, .method sig (Values.encode sig.params (c.caller, c.self, id, ()))⟩

def consume (c : Context) (s : State) : Interaction :=
  let sig := IAccessManager.consumeScheduledOp.sig
  ⟨current s, 0, .method sig (Values.encode sig.params (c.caller, c.input.data.toList, ()))⟩

def decided (c : Context) (s : State) (id : BitVec 32) (now : Bool) (delay : U32) : Prop :=
  ∃ out post, c.oracle.respond c.toEnv (query c s id) s = .ok (out, post) ∧
    received IAccessManager.canCall.sig.result out = .ok (now, delay, ())

def valid (c : Context) (s : State) (a : Address) : Prop :=
  a ≠ 0 ∧ c.oracle.hasCode a (s.account c.self a)

instance (a : Address) : Decidable (valid c s a) := by unfold valid; infer_instance

def Updated (s : State) (a : Address) (result : Result Unit) : Prop :=
  ∃ post, result = .ok ((), post) ∧ current post = a ∧
    post.logs = ⟨Event.AuthorityUpdated.decl, (a, ())⟩ :: s.logs ∧
    ∀ {τ : Ty} (p : Place (.value τ)), ¬p.Within manager.place → post.get p = s.get p

def rejected (a : Address) : Failure :=
  .error Error.AccessManagedInvalidAuthority.decl [a.toWord]

def denied (c : Context) : Failure :=
  .error Error.AccessManagedUnauthorized.decl [c.caller.toWord]

theorem initialized (a : Address) :
    let result := (init (ι := ι) (.var a)).toUnit.run c s
    if valid c s a then Updated s a result else result = .error (rejected a) := by
  by_cases zero : a = 0#160
  · simp [zero, init, evm_simp, hasCode, valid, rejected, Ty.encode, Address.toWord]
  cases live : c.oracle.hasCode a (s.account c.self a)
  · simp [init, evm_simp, hasCode, valid, zero, live]; rfl
  · simp [init, evm_simp, hasCode, valid, zero, live]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp [current, evm_simp]
    · rfl
    · intro τ p outside
      exact s.get_set_of_not_within a outside

theorem rotated (next : Address) :
    let result :=
      (IAccessManaged.setAuthority.sig.implement (ι := ι) setAuthority).call (next, ()) c s
    if c.caller ≠ 0 ∧ c.caller = current s then
      if valid c s next then Updated s next result else result = .error (rejected next)
    else result = .error (denied c) := by
  by_cases zero : c.caller = 0#160
  · simp [setAuthority, evm_simp, zero, denied]; rfl
  by_cases eq : c.caller = s.read manager.region manager.name [] .address
  · by_cases empty : next = 0#160
    · simp [setAuthority, current, valid, evm_simp, zero, ← eq, hasCode, empty]; rfl
    cases live : c.oracle.hasCode next (s.account c.self next)
    · simp [setAuthority, current, valid, evm_simp, zero, ← eq, hasCode, live, empty]; rfl
    · simp [setAuthority, current, valid, evm_simp, zero, ← eq, hasCode, live, empty]
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · simp [current, evm_simp]
      · rfl
      · intro τ p outside
        exact s.get_set_of_not_within next outside
  · simp [setAuthority, current, evm_simp, zero, eq]; rfl

theorem observations :
    (IAccessManaged.authority.sig.implement (ι := ι) authority).call () c s =
      .ok (current s, s) ∧
    (IAccessManaged.isConsumingScheduledOp.sig.implement (ι := ι)
        isConsumingScheduledOp).call () c s =
      .ok ((if active s then magic else 0#32), s) := by
  cases h : s.read consuming.region consuming.name [] .bool <;>
    simp [authority, current, isConsumingScheduledOp, active, evm_simp, h]

/-- The manager observes the flag while consuming this exact request. -/
def pending (c : Context) (s : State) :=
  (s.set consuming.place true).record (.call (consume c s))

section
attribute [-evm_simp] received Except.bind_eq_ok encodedStatic

theorem permits (id : BitVec 32) (now : Bool) (delay : U32)
    (answer : decided c s id now delay) :
    let result := (check id (ι := ι)).toUnit.run c s
    if now then result = .ok ((), s)
    else if delay = 0 then result = .error (denied c)
    else if active s then result = .error (.error Lock.Error.Reentered.decl [])
    else result = (c.oracle.respond c.toEnv (consume c s) (pending c s)).map
      fun r => ((), r.2.set consuming.place false) := by
  obtain ⟨out, post, answer, result⟩ := answer
  simp only [check, authority, IAccessManager.Handle.canCall, msgData, Lock.holding, Lock.whenFree,
    evm_simp, query, current, decide_true, ↓reduceIte] at answer ⊢
  have args : Args.encoded (τs := [.address, .address, .bytes4]) (caller, self, .const id, ()) c =
      .ok (Values.encode [.address, .address, .bytes4] (c.caller, c.self, id, ())) := by rfl
  erw [args, Except.ok_bind, answer, Except.ok_bind, result]
  cases now
  · by_cases zero : delay = 0#32
    · simp [evm_simp, Values.get, zero]; rfl
    have pos : 0#32 < delay := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.zero_mod, Nat.pos_iff_ne_zero]
      exact fun e => zero (BitVec.eq_of_toNat_eq e)
    cases flag : s.read consuming.region consuming.name [] .bool
    · simp [active, evm_simp, Values.get, pos, flag, zero]
      change (c.oracle.respond c.toEnv (consume c s) (pending c s) >>= fun x =>
        received .unit x.1 >>= fun _ => .ok ((), x.2.set consuming.place false)) = _
      cases c.oracle.respond c.toEnv (consume c s) (pending c s) <;> rfl
    · simp [active, evm_simp, Values.get, pos, flag, zero]; rfl
  · simp [evm_simp, Values.get]

/-- A transport failure or a reply rejected by the ABI decoder cannot
authorize a call. -/
theorem unavailable (id : BitVec 32) (e : Failure)
    (refusal : (c.oracle.respond c.toEnv (query c s id) s >>= fun r =>
      received IAccessManager.canCall.sig.result r.1) = .error e) :
    (check id (ι := ι)).toUnit.run c s = .error e := by
  simp only [check, authority, IAccessManager.Handle.canCall, evm_simp, query, current,
    decide_true, ↓reduceIte] at refusal ⊢
  have args : Args.encoded (τs := [.address, .address, .bytes4]) (caller, self, .const id, ()) c =
      .ok (Values.encode [.address, .address, .bytes4] (c.caller, c.self, id, ())) := by rfl
  erw [args, Except.ok_bind]
  generalize c.oracle.respond _ _ _ = reply at refusal ⊢
  cases reply with
  | error _ => exact congrArg Except.error (Except.error.inj refusal)
  | ok pair =>
    rw [Except.ok_bind] at refusal
    erw [Except.ok_bind, refusal]
    rfl

end

theorem routes (m : Module ι) : (manage m).methods =
    [{ IAccessManaged.authority.sig.implement authority with claims := [authorityClaim, flagClaim] },
     IAccessManaged.setAuthority.sig.implement setAuthority,
     IAccessManaged.isConsumingScheduledOp.sig.implement isConsumingScheduledOp] ++
    m.methods.map protect := rfl

theorem probe : active (pending c s) = true ∧
    (IAccessManaged.isConsumingScheduledOp.sig.implement (ι := ι) isConsumingScheduledOp).call ()
      c (pending c s) = .ok (
        (selector IAccessManaged.isConsumingScheduledOp.sig.name
          IAccessManaged.isConsumingScheduledOp.sig.params).setWidth 32, pending c s) := by
  rw [(observations (ι := ι) c _).2]
  simp [active, pending, evm_simp, magic]

theorem entry (m : Method ι) (args : Values m.params) :
    (protect m).sig = m.sig ∧
    (protect m).call args c s =
      if m.mutability = .view then m.call args c s
      else ((check (m.selector.setWidth 32) (ι := ι)).toUnit.run c s).bind fun r =>
        m.call args c r.2 := by
  refine ⟨rfl, ?_⟩
  exact (Method.call_around _ m args c s).trans (by
    cases h : m.mutability <;> rfl)

/-- A mutable method runs only on immediate permission or after the
current authority actually accepted a consumption from the original caller.
Success of that external call is the manager's attestation of readiness.
The payload includes all trailing bytes. -/
def Authorized (c : Context) (s : State) (m : Method ι) (before : State) : Prop :=
  let id := m.selector.setWidth 32
  (∃ delay, decided c s id true delay ∧ before = s) ∨
  (∃ delay out post, decided c s id false delay ∧ delay ≠ 0 ∧ active s = false ∧
    c.oracle.respond c.toEnv (consume c s) (pending c s) = .ok (out, post) ∧
    before = post.set consuming.place false ∧ active before = false)

theorem authorized (m : Method ι) (mutable : m.mutability ≠ .view) (args : Values m.params)
    (v : m.result.denote) (after : State)
    (ok : (protect m).call args c s = .ok (v, after)) :
    ∃ before, Authorized c s m before ∧ m.call args c before = .ok (v, after) := by
  rw [(entry c s m args).2, ite_eq_right mutable] at ok
  obtain ⟨⟨_, before⟩, passed, ran⟩ := (Except.bind_eq_ok _ _ _).mp ok
  refine ⟨before, ?_, ran⟩
  let id := m.selector.setWidth 32
  cases resp : c.oracle.respond c.toEnv (query c s id) s with
  | error e =>
    rw [unavailable c s id e (by rw [resp]; rfl)] at passed
    contradiction
  | ok r =>
    cases ans : received IAccessManager.canCall.sig.result r.1 with
    | error e =>
      rw [unavailable c s id e (by rw [resp]; exact ans)] at passed
      contradiction
    | ok pair =>
      obtain ⟨now, delay, _⟩ := pair
      have h : decided c s id now delay := ⟨_, _, resp, ans⟩
      have law := permits (ι := ι) c s id now delay h
      cases now
      · by_cases no : delay = 0
        · simp [no] at law
          rw [law] at passed
          contradiction
        cases busy : active s
        · simp only [no, busy, Bool.false_eq_true, ↓reduceIte] at law
          rw [law] at passed
          cases consumed : c.oracle.respond c.toEnv (consume c s) (pending c s) with
          | error e => rw [consumed] at passed; cases passed
          | ok r =>
            rw [consumed] at passed
            cases passed
            exact .inr ⟨delay, _, _, h, no, busy, consumed, rfl, by simp [active, evm_simp]⟩
        · simp only [no, busy, Bool.false_eq_true, ↓reduceIte] at law
          rw [law] at passed
          contradiction
      · simp only [↓reduceIte] at law
        rw [law] at passed
        exact .inl ⟨delay, h, (congrArg Prod.snd (Except.ok.inj passed)).symm⟩

/-- Exactly the application's routes follow the three administration
methods. Public writes keep their original handlers. All other routes
carry the policy characterized by `entry` and `authorized`. -/
theorem classified (app : Module ι) (choices : Writes app) (m : Method ι) :
    m ∈ (manage app choices).methods.drop 3 ↔
      ∃ original ∈ app.methods,
        (original.sig ∈ choices.publicWrites ∧ m = original) ∨
        ((original.mutability = .view ∨ original.sig ∈ choices.restricted) ∧
          m = protect original) := by
  change m ∈ app.methods.map choices.apply ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨orig, mem, rfl⟩
    refine ⟨orig, mem, ?_⟩
    by_cases exempt : orig.sig ∈ choices.publicWrites
    · exact .inl ⟨exempt, by simp [Writes.apply, exempt]⟩
    refine .inr ⟨?_, by simp [Writes.apply, exempt]⟩
    by_cases view : orig.mutability = .view
    · exact .inl view
    have write : orig.sig ∈ writesOf app :=
      List.mem_map.mpr ⟨orig, List.mem_filter.mpr ⟨mem, by simp [view]⟩, rfl⟩
    exact .inr ((choices.covers _ write).resolve_right exempt)
  · rintro ⟨orig, mem, ⟨exempt, rfl⟩ | ⟨guarded, rfl⟩⟩
    · exact ⟨m, mem, by simp [Writes.apply, exempt]⟩
    have blocked : orig.sig ∉ choices.publicWrites := by
      rcases guarded with view | protectedWrite
      · intro exempt
        obtain ⟨other, present, same⟩ := List.mem_map.mp
          (choices.installed _ (List.mem_append.mpr (.inr exempt)))
        have sameKind : other.mutability = orig.mutability := congrArg Sig.mutability same
        have mutable := (List.mem_filter.mp present).2
        simp [sameKind, view] at mutable
      · exact choices.separate _ protectedWrite
    exact ⟨orig, mem, by simp [Writes.apply, blocked]⟩

theorem reservations (m : Module ι) :
    ((manage m).methods.flatMap Method.claims).take 2 = [authorityClaim, flagClaim] ∧
    authorityClaim.single = true ∧ flagClaim.single = true ∧
    ∀ {κ : Operand} {τ} (st : Stmt Ty.denote κ τ),
      (authorityClaim.initial st ↔ Setup st) ∧ ¬flagClaim.initial st ∧
      (authorityClaim.entry st ↔ Stmt.Protected manager.decl Management st) ∧
      (flagClaim.entry st ↔ Stmt.Protected consuming.decl Schedule st) := by
  exact ⟨rfl, rfl, rfl, fun _ => ⟨Iff.rfl, fun h => h, Iff.rfl, Iff.rfl⟩⟩

/-! ## A part under a manager -/

variable {κ : Operand} {params : List Operand}

/-- The constructor of a managed part validates the authority, its first
argument, and then is the part's own at the others. -/
theorem setup_managed (p : Part params ι) (writes : Writes p.module) (a : Address)
    (args : Values (params.map Operand.ty)) :
    Fn.apply ((managed p writes).setup (κ := κ)) (a, args) =
      .bind (init (.var a)).toUnit fun _ => Fn.apply (p.setup (κ := κ)) args :=
  Fn.apply_map _ _ args

/-- A managed part has the managed module of the part. It is set up at the
authority's cell before the part's cells, and reserves what the part does. -/
theorem managed_parts (p : Part params ι) (writes : Writes p.module) :
    (managed p writes).module = manage p.module writes ∧
    (managed p writes).cells = ⟨manager.ref⟩ :: p.cells ∧
    (managed p writes).claims = p.claims :=
  ⟨rfl, rfl, rfl⟩

end Omegyu.Std.AccessManaged
