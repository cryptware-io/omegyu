import Omegyu.Logic.Arguments
import Omegyu.Logic.Parts
import Omegyu.Std.Security.Initializable
import Omegyu.Std.Security.Capability.Law

/-! # Initialization, ordering and replay protection

`initialized` says what a successful initializer did: on an account
without code and at version zero, it ran the part's constructor once, in
the busy state, and completed version one. The constructor of parts side
by side is each part's in order, by `Part.setup_append` and the `run_join`
laws of `Omegyu/Logic/Parts.lean`.

With a passing control, reversing the prior-version test, clearing the
busy word or logging the old version broke `execution`. Permitting a
live account broke `began`. Dropping authorization broke `advanced`.

On 2026-12-19, in a copy of the module beside an unchanged copy that
passed: putting the initializer after the part's methods broke `installed`
and `inventory`. Skipping the test for code in `init` broke `initialized`.
Dropping the part's cells in `hosted` broke `inventory`. A copy of
`Part.Cell.Distinct` that accepts any two cells under one root failed the
proof of `separate`.
-/

namespace Omegyu.Std.Initializable

variable {ι κ : Operand} {params : List Operand} {c : Context} {s post : State}
  {body : Stmt Ty.denote ι .unit}

def completed (s : State) (n : U64) :=
  (s.set version.place (n.setWidth 256)).log ⟨Event.Initialized.decl, (n, ())⟩

theorem completed_version (s : State) (n : U64) :
    (completed s n).get version.place = n.setWidth 256 := by
  simp [completed, evm_simp]

theorem execution (prior next : U64) (body : Stmt Ty.denote ι .unit) (c : Context) (s : State) :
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
    auth.Allows (ι := ι) c s ∧ s.get version.place = m.prior.setWidth 256 ∧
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

theorem blocked (m : Migration) (body : Stmt Ty.denote ι .unit)
    (held : s.get version.place = busy) :
    (step m.prior m.next body).toUnit.run c s =
      .error (.error Error.InvalidInitialization.decl []) := by
  rw [execution, held]
  have ne : busy ≠ m.prior.setWidth 256 := by
    change (0x10000000000000000 : U256) ≠ _
    bv_omega
  simp only [ne, ↓reduceIte]

/-- The initializer takes priority over all the part's methods. -/
theorem installed (p : Part params .unit) :
    (module p).methods.find? (sig params).reaches = some (entry p) ∧
    (entry (κ := .unit) p).sig = sig params := by
  have reaches : (sig params).reaches (entry (κ := .unit) p) = true := by
    change decide ("initialize" = "initialize" ∧
      params.map Operand.ty = params.map Operand.ty) = true
    simp
  change (entry p :: p.module.methods).find? (sig params).reaches = _ ∧ _
  exact ⟨by rw [List.find?_cons, reaches], rfl⟩

/-- A successful initializer ran the part's constructor once, in the busy
state of an account without code, and completed the first version. -/
theorem initialized (p : Part params .unit) (args : Values (params.map Operand.ty))
    (ok : (entry (κ := κ) p).call args c s = .ok ((), post)) :
    c.oracle.hasCode c.self (s.account c.self c.self) = false ∧ s.get version.place = 0 ∧
    post.get version.place = 1 ∧
    ∃ mid, (Fn.apply (p.setup (κ := κ)) args).indexed.run c (s.set version.place busy) =
        .ok ((), mid) ∧
      post = completed mid 1 := by
  change (Fn.apply (Fn.map (fun body => (start body).toUnit) (p.setup (κ := κ))) args).indexed.run
    c s = _ at ok
  rw [Fn.apply_map] at ok
  obtain ⟨fresh, zero, mid, ran, rfl⟩ :=
    began (body := (Fn.apply (p.setup (κ := κ)) args).indexed) ok
  exact ⟨fresh, zero, completed_version _ _, mid, ran, rfl⟩

/-- The code behind proxies answers the initializer, then the part's
methods, and declares the initializer's interface before the part's. The
contract `Part.proxied` makes has these methods and no constructor code. -/
theorem inventory (p : Part params .unit) :
    (hosted p).module.methods = entry p :: p.module.methods ∧
    (hosted p).module.interfaces = [sig params] :: p.module.interfaces ∧
    (hosted p).cells = p.cells :=
  ⟨rfl, rfl, rfl⟩

/-- Parts that a contract takes are set up at cells that no call confuses:
of two under one root, the paths never lead to the same place. -/
theorem separate (cells : List Part.Cell) (distinct : cells.Pairwise Part.Cell.Distinct)
    (i j : Nat) (hi : i < cells.length) (hj : j < cells.length) (before : i < j)
    (region : cells[i].ref.region = cells[j].ref.region)
    (name : cells[i].ref.name = cells[j].ref.name) {path : List Step}
    (found : cells[i].ref.path.eval c = .ok path) :
    cells[j].ref.path.eval c ≠ .ok path := by
  rcases List.pairwise_iff_getElem.mp distinct i j hi hj before with r | n | apart
  · contradiction
  · contradiction
  · exact apart c path found

end Omegyu.Std.Initializable
