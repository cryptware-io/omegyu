import Omegyu.Logic.Check
import Omegyu.Logic.Derive
import Omegyu.Logic.Index
import Omegyu.Std.Security.Ownable

/-!
# Two-step ownership laws

The laws hold at any resolved storage location. A zero address denotes
absence, even in contexts with a simulated zero caller.

Well-typed mutations with passing controls on 2026-12-14

* Removing the zero check broke `requireAccount_run`. Using the nominee
  as the authority broke `onlyOwner_run`. Misbinding pendingOwner broke
  `routes`, which binds both observations in `views`.
* Inverting the initial address check or setting the owner to the caller
  broke `initialized`.
* Immediate handoff, nominating the caller, skipping the owner check and
  emitting the completion event each broke `nominated`.
* Checking the owner on acceptance, retaining a pending account or leaving
  the previous owner in place broke `accepted`. Retaining the owner or
  skipping authorization broke `renounced`. These transition laws supply
  the postconditions projected by `Handoff.of_ok`.
-/

namespace Omegyu.Std.Ownable

variable {ι : Operand}

abbrev Location := Place (Shape.of State)

def entitled (caller role : Address) : Prop := caller ≠ 0 ∧ caller = role

instance (caller role : Address) : Decidable (entitled caller role) := by
  unfold entitled
  infer_instance

@[evm_simp] theorem requireAccount_run (o : Store Ty.denote Address) (ρ : Ty)
    (k : Unit → Stmt Ty.denote ι ρ) (c : Context) (s : Omegyu.State) :
    ((requireAccount o) ρ k).run c s = o.path.eval c >>= fun path =>
      if entitled c.caller (s.get (o.toPlace path)) then (k ()).run c s
      else .error (.error Error.OwnableUnauthorizedAccount.decl (Ty.address.encode c.caller)) := by
  cases h : o.path.eval c with
  | error failure => simp [requireAccount, evm_simp, h]
  | ok path =>
    simp only [requireAccount, evm_simp, h, entitled]
    split <;> simp_all [evm_simp]

theorem requireAccount_indexed_run (o : Store Ty.denote Address) (ρ : Ty)
    (k : Unit → Stmt Ty.denote ι ρ) (c : Context) (s : Omegyu.State)
    (live : o.path.Live o.region o.name c s) :
    ((requireAccount o) ρ k).indexed.run c s = o.path.eval c >>= fun path =>
      if entitled c.caller (s.get (o.toPlace path)) then (k ()).indexed.run c s
      else .error (.error Error.OwnableUnauthorizedAccount.decl (Ty.address.encode c.caller)) := by
  cases h : o.path.eval c with
  | error failure => simp [requireAccount, evm_simp, live.run, h]
  | ok path =>
    simp only [requireAccount, evm_simp, live.run, h, entitled]
    split <;> simp_all [evm_simp]

@[evm_simp] theorem onlyOwner_run (o : Store Ty.denote State) (ρ : Ty)
    (k : Unit → Stmt Ty.denote ι ρ) (c : Context) (s : Omegyu.State) :
    ((onlyOwner o) ρ k).run c s = o.path.eval c >>= fun path =>
      if entitled c.caller (s.get (o.toPlace path).fst) then (k ()).run c s
      else .error (.error Error.OwnableUnauthorizedAccount.decl (Ty.address.encode c.caller)) := by
  cases h : o.path.eval c <;> simp [onlyOwner, evm_simp, h] <;> rfl

theorem onlyOwner_isCheck (o : Store Ty.denote State) : (onlyOwner (ι := ι) o).IsCheck :=
  Code.IsCheck.load_requireElse _ _ fun _ => Code.Fails.revertWith _ _

structure Changed (s post : Omegyu.State) (p : Location) (owner pending : Address)
    (event : Emitted) : Prop where
  current : post.get p.fst = owner
  nominee : post.get p.snd = pending
  logged : post.logs = event :: s.logs
  frame : ∀ {τ : Ty} (q : Place (.value τ)), ¬q.Within p → post.get q = s.get q

def Handoff (result : Result Unit) (c : Context) (s : Omegyu.State) (p : Location)
    (authorized owner pending : Address) (event : Emitted) : Prop :=
  if entitled c.caller authorized then
    ∃ post, result = .ok ((), post) ∧ Changed s post p owner pending event
  else result = .error (.error Error.OwnableUnauthorizedAccount.decl [c.caller.toWord])

theorem Handoff.of_ok {result : Result Unit} {c : Context} {s post : Omegyu.State}
    {p : Location} {role owner pending : Address} {event : Emitted}
    (law : Handoff result c s p role owner pending event)
    (ok : result = .ok ((), post)) :
    entitled c.caller role ∧ Changed s post p owner pending event := by
  unfold Handoff at law
  split at law
  · obtain ⟨_, done, changed⟩ := law
    rw [ok] at done
    cases done
    exact ⟨by assumption, changed⟩
  · rw [ok] at law
    contradiction

variable (o : StoreOf State) {path : List Step} (c : Context) (s : Omegyu.State)
  (resolved : (o (V := Ty.denote)).path.eval c = .ok path)

theorem routes : (module (ι := ι) o).methods =
    [IOwnable.owner.sig.implement o.owner.load,
     IOwnable.pendingOwner.sig.implement o.pendingOwner.load,
     IOwnable.transferOwnership.sig.implement (transferOwnership o),
     IOwnable.acceptOwnership.sig.implement (acceptOwnership o),
     IOwnable.renounceOwnership.sig.implement (renounceOwnership o)] := rfl

include resolved

section

variable (live : (o (V := Ty.denote)).path.Live (o (V := Ty.denote)).region (o (V := Ty.denote)).name c s)
include live

theorem views :
    let place := (o (V := Ty.denote)).toPlace path
    (IOwnable.owner.sig.implement (ι := ι) o.owner.load).call () c s = .ok (s.get place.fst, s) ∧
    (IOwnable.pendingOwner.sig.implement (ι := ι) o.pendingOwner.load).call () c s =
      .ok (s.get place.snd, s) := by
  simp [evm_simp, resolved, live.run]

theorem nominated (next : Address) :
    let place := (o (V := Ty.denote)).toPlace path
    Handoff ((IOwnable.transferOwnership.sig.implement (ι := ι) (transferOwnership o)).call
      (next, ()) c s) c s place (s.get place.fst) (s.get place.fst) next
      ⟨Event.OwnershipTransferStarted.decl, (s.get place.fst, next, ())⟩ := by
  simp only [transferOwnership, onlyOwner, evm_simp]
  rw [requireAccount_indexed_run _ _ _ _ _ live]
  simp only [evm_simp, resolved, live.run]
  unfold Handoff
  split
  · rename_i h
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · simp [evm_simp]
    · simp [evm_simp]
    · rw [← h.2]
      simp [evm_simp]
    · intro τ q outside
      have ne := Place.ne_of_not_within outside [.snd]
      simp [evm_simp, ne]
  · rfl

theorem accepted :
    let place := (o (V := Ty.denote)).toPlace path
    Handoff ((IOwnable.acceptOwnership.sig.implement (ι := ι) (acceptOwnership o)).call () c s)
      c s place (s.get place.snd) c.caller 0
      ⟨Event.OwnershipTransferred.decl, (s.get place.fst, c.caller, ())⟩ := by
  have next := live.write resolved (o (V := Ty.denote)).region (o (V := Ty.denote)).name
    (path ++ [.snd]) .address (0#160) (by simp)
  simp only [acceptOwnership, evm_simp]
  rw [requireAccount_indexed_run _ _ _ _ _ live]
  simp only [evm_simp, resolved, live.run, next.run]
  unfold Handoff
  split
  · refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · simp [evm_simp]
    · simp [evm_simp]
    · simp [evm_simp]
    · intro τ q outside
      have fst := Place.ne_of_not_within outside [.fst]
      have snd := Place.ne_of_not_within outside [.snd]
      simp [evm_simp, fst, snd]
  · rfl

theorem renounced :
    let place := (o (V := Ty.denote)).toPlace path
    Handoff ((IOwnable.renounceOwnership.sig.implement (ι := ι) (renounceOwnership o)).call () c s)
      c s place (s.get place.fst) 0 0
      ⟨Event.OwnershipTransferred.decl, (s.get place.fst, 0, ())⟩ := by
  have next := live.write resolved (o (V := Ty.denote)).region (o (V := Ty.denote)).name
    (path ++ [.snd]) .address (0#160) (by simp)
  simp only [renounceOwnership, onlyOwner, evm_simp]
  rw [requireAccount_indexed_run _ _ _ _ _ live]
  simp only [evm_simp, resolved, live.run, next.run]
  unfold Handoff
  split
  · rename_i h
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · simp [evm_simp]
    · simp [evm_simp]
    · rw [← h.2]
      simp [evm_simp]
    · intro τ q outside
      have fst := Place.ne_of_not_within outside [.fst]
      have snd := Place.ne_of_not_within outside [.snd]
      simp [evm_simp, fst, snd]
  · rfl

end

theorem initialized (admin : Address) (ρ : Ty) (k : Unit → Stmt Ty.denote ι ρ)
    (fresh : s.get ((o (V := Ty.denote)).toPlace path).snd = 0) :
    let outcome := (init o (.var admin) ρ k).run c s
    if admin = 0 then outcome = .error (.error Error.OwnableInvalidOwner.decl [0])
    else ∃ post, outcome = (k ()).run c post ∧ Changed s post ((o (V := Ty.denote)).toPlace path)
      admin 0 ⟨Event.OwnershipTransferred.decl, (0, admin, ())⟩ := by
  dsimp only
  split
  · rename_i h
    subst admin
    simp [init, evm_simp, resolved]
    rfl
  · rename_i h
    simp only [init, evm_simp, resolved]
    have yes : (!decide (admin = 0#160)) = true := by simpa using h
    rw [ite_eq_left yes]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · simp [evm_simp]
    · simpa [evm_simp] using fresh
    · simp [evm_simp]
    · intro τ q outside
      have fst := Place.ne_of_not_within outside [.fst]
      simp [evm_simp, fst]

end Omegyu.Std.Ownable
