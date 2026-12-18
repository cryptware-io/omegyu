import Omegyu.Logic.Arguments
import Omegyu.Std.Security.Initializable
import Omegyu.Std.Security.Capability.Law

/-! # Initialization, ordering and replay protection

With a passing control, reversing the prior-version test, clearing the
busy word or logging the old version broke `execution`. Permitting a
live account broke `began`. Dropping authorization broke `advanced`.
Omitting the first hook, passing an empty schedule or removing component
methods broke `scheduled`, `initialized` and `inventory` respectively.
Allowing aliasing cells broke `separate`. Removing the initializer from
the module broke `Plan.installed`.
-/

namespace Omegyu.Std.Initializable

variable {ts : List Ty} {c : Context} {s post : State} {body : Stmt Ty.denote .unit}

def completed (s : State) (n : U64) :=
  (s.set version.place (n.setWidth 256)).log ⟨Event.Initialized.decl, (n, ())⟩

theorem completed_version (s : State) (n : U64) :
    (completed s n).get version.place = n.setWidth 256 := by
  simp [completed, evm_simp]

theorem execution (prior next : U64) (body : Stmt Ty.denote .unit) (c : Context) (s : State) :
    (step prior next body).toUnit.run c s =
      if s.get version.place = prior.setWidth 256 then
        (body.run c (s.set version.place busy)).map fun r => ((), completed r.2 next)
      else .error (.error Error.InvalidInitialization.decl []) := by
  split <;> rename_i h <;>
    simp only [step, completed, Root.ref, Root.place, evm_simp, decide_eq_true_eq] at h ⊢
  · simp only [h, ↓reduceIte]
    cases body.run c (s.write version.region version.name [] .u256 busy) <;> rfl
  · simp only [h, ↓reduceIte]

theorem began (ok : (start body).toUnit.run c s = .ok ((), post)) :
    c.oracle.hasCode c.self (s.account c.self c.self) = false ∧ s.get version.place = 0 ∧
    ∃ mid, body.run c (s.set version.place busy) = .ok ((), mid) ∧ post = completed mid 1 := by
  have action : (start body).toUnit.run c s =
      if c.oracle.hasCode c.self (s.account c.self c.self) then
        .error (.error Error.InvalidInitialization.decl []) else (step 0 1 body).toUnit.run c s := by
    cases h : c.oracle.hasCode c.self (s.account c.self c.self) <;>
      simp [start, hasCode, evm_simp, h]
  rw [action, execution] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  generalize done : body.run c (s.set version.place busy) = result at ok
  rcases result with e | ⟨⟨⟩, mid⟩
  · contradiction
  cases ok
  exact ⟨by simp_all, by assumption, mid, rfl, rfl⟩

theorem advanced (m : Migration) (auth : Authority)
    (ok : (migrate m auth body).toUnit.run c s = .ok ((), post)) :
    auth.Allows c s ∧ s.get version.place = m.prior.setWidth 256 ∧
    post.get version.place = m.next.setWidth 256 ∧ s.get version.place < post.get version.place ∧
    ∃ mid, body.run c (s.set version.place busy) = .ok ((), mid) ∧ post = completed mid m.next := by
  obtain ⟨allowed, ran⟩ := auth.authorize_ok
    (k := fun _ => (step m.prior m.next body).toUnit) ok
  rw [execution] at ran
  split at ran <;> try contradiction
  rename_i before
  generalize done : body.run c (s.set version.place busy) = result at ran
  rcases result with e | ⟨⟨⟩, mid⟩
  · contradiction
  cases ran
  refine ⟨allowed, before, completed_version _ _, ?_, mid, rfl, rfl⟩
  rw [before, completed_version]
  have less := m.valid.2
  bv_omega

theorem blocked (m : Migration) (body : Stmt Ty.denote .unit)
    (held : s.get version.place = busy) :
    (step m.prior m.next body).toUnit.run c s =
      .error (.error Error.InvalidInitialization.decl []) := by
  rw [execution, held]
  have ne : busy ≠ m.prior.setWidth 256 := by
    change (0x10000000000000000 : U256) ≠ _
    bv_omega
  simp only [ne, ↓reduceIte]

theorem applied :
    {params : List Ty} → (f : Args Ty.denote params → Code Ty.denote Unit) →
    (args : Values params) →
      Fn.apply (Handler.toUnitFn (Handler.ofArgs f)) args = (f (Values.vars args)).toUnit
  | [], _, _ => rfl
  | _ :: _, f, (x, xs) => applied (fun rest => f (.var x, rest)) xs

/-- Projecting a component neither adds effects nor changes its return path. -/
theorem Part.invoke_on {V : Ty → Type} {us : List Ty} (p : Part ts)
    (project : {W : Ty → Type} → Curried W (Args.Input W ts) us) (args : Args V us) :
    (p.on project).invoke args =
      p.invoke (Args.collect (Curried.apply project args)) :=
  Curried.apply_ofArgs (fun xs => p.invoke (Args.collect (Curried.apply project xs))) args

def prepare (c : Context) (args : Values ts) (s : State) (p : Part ts) :
    Except Failure State := (p.invoke (Values.vars args)).toUnit.indexed.run c s |>.map Prod.snd

theorem scheduled (parts : List (Part ts)) (args : Values ts) (c : Context) (s : State) :
    (run (Values.vars args) parts).toUnit.indexed.run c s =
      (parts.foldlM (prepare c args) s).map fun st => ((), st) := by
  induction parts generalizing s with
  | nil => rfl
  | cons p ps ih =>
    change (Stmt.bind (p.invoke (Values.vars args)).toUnit
      (fun _ => (run (Values.vars args) ps).toUnit)).indexed.run _ _ = _
    rw [Stmt.indexed, Stmt.run, List.foldlM_cons]
    unfold prepare
    cases h : (p.invoke (Values.vars args)).toUnit.indexed.run c s with
    | error e => rfl
    | ok r => exact ih r.2

/-- The initializer takes priority over all component methods. -/
theorem Plan.installed (plan : Plan ts) :
    plan.module.methods.find? plan.sig.reaches = some plan.entry ∧
    plan.entry.sig = plan.sig := by
  have reaches : plan.sig.reaches plan.entry = true := by
    change decide (plan.sig.name = plan.sig.name ∧ ts = ts) = true
    simp
  change (plan.entry :: plan.api.methods).find? plan.sig.reaches = _ ∧ _
  exact ⟨by rw [List.find?_cons, reaches], rfl⟩

theorem initialized (plan : Plan ts) (args : Values ts)
    (ok : plan.entry.call args c s = .ok ((), post)) :
    c.oracle.hasCode c.self (s.account c.self c.self) = false ∧ s.get version.place = 0 ∧
    post.get version.place = 1 ∧
    ∃ mid, plan.parts.foldlM (prepare c args) (s.set version.place busy) = .ok mid ∧
      post = completed mid 1 := by
  let f := fun xs : Args Ty.denote ts => start (run xs plan.parts).toUnit
  change (Fn.apply (Handler.toUnitFn (Handler.ofArgs f)) args).indexed.run c s = _ at ok
  rw [applied] at ok
  obtain ⟨fresh, zero, mid, ran, rfl⟩ := began (body := (run (Values.vars args) plan.parts).toUnit.indexed) ok
  rw [scheduled] at ran
  refine ⟨fresh, zero, completed_version _ _, mid, ?_, rfl⟩
  cases h : plan.parts.foldlM (prepare c args) (s.set version.place busy) <;>
    rw [h] at ran <;> cases ran
  rfl

theorem inventory (plan : Plan ts) :
    plan.module.methods.drop 1 = plan.parts.flatMap (fun p => p.api.methods) ∧
    plan.module.interfaces = [plan.sig] :: plan.parts.flatMap (fun p => p.api.interfaces) := by
  suffices ∀ ps : List (Part ts),
      let m := ps.foldr (fun part rest => Part.api part ++ rest) (Module.ofMethods [])
      m.methods = ps.flatMap (fun p => p.api.methods) ∧
      m.interfaces = ps.flatMap (fun p => p.api.interfaces) from
    ⟨(this plan.parts).1, congrArg ([plan.sig] :: ·) (this plan.parts).2⟩
  intro ps
  induction ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    exact ⟨congrArg (p.api.methods ++ ·) ih.1, congrArg (p.api.interfaces ++ ·) ih.2⟩

theorem separate (plan : Plan ts) (i j : Nat) (hi : i < plan.parts.length)
    (hj : j < plan.parts.length) (before : i < j)
    (region : plan.parts[i].cell.region = plan.parts[j].cell.region)
    (name : plan.parts[i].cell.name = plan.parts[j].cell.name) {path : List Step}
    (found : plan.parts[i].cell.path.eval c = .ok path) :
    plan.parts[j].cell.path.eval c ≠ .ok path := by
  rcases List.pairwise_iff_getElem.mp plan.distinct i j hi hj before with r | n | apart
  · contradiction
  · contradiction
  · exact apart c path found

end Omegyu.Std.Initializable
