import Omegyu.Std.Security.Initializable.Law
import Omegyu.Std.Security.Restricted.Law
import Omegyu.Logic.Policy
import Omegyu.Logic.Encoding
import Omegyu.Logic.Given

/-! # Running the same methods with their value kept in storage

`call` identifies the entire result of a kept method, including errors,
logs and effects: it is its source's, where the stored value is installed.
`setup` says that the kept constructor runs the source's and stores what
it returned. `initialized` connects successful setup behind a proxy to
the source's constructor in the busy state. Its token, feed and
arithmetic premises still apply. `frame` and `init_frame` inherit the
external call surfaces of the contract that the same part deploys as.
`inventory` splits every route behind the proxy into setup or a kept
source method, and `reserved` names the claims the initializer carries.

On 2026-12-19, in a copy of `Initializable.lean` beside an unchanged copy
that passed: reading zero in place of the stored value broke `call`.
Storing nothing in the kept constructor broke `setup`. Dropping the claim
on the stored value broke `reserved`. Keeping no method, or putting the
initializer after the part's methods, broke `inventory`. Skipping the test
for code broke `init_frame`. `initialized` rests on
`Initializable.initialized` and `setup`, and `frame` on `call` and
`Restricted.frame`, whose rejected changes are recorded with them.

Allowing a store without an available write broke `write_effect`. Giving
`Kept.first` permission for any initializer body broke `exclusive`. The
unchanged module passed before and after both checks.
-/

namespace Omegyu.Std.Initializable.Kept

variable {ι κ : Operand} {params : List Operand}

/-- A checked statement either leaves its permission intact and only reads
the reserved root, or consumes an available write. Both cases must satisfy
the continuation, including all possible results of a bind. -/
theorem write_effect (reserved : FieldDecl) {τ : Ty} (st : Stmt Ty.denote κ τ)
    {available : Bool} {next : Bool → Prop} (ok : checkWrite reserved st available next) :
    (Stmt.Protected reserved Read st ∧ next available) ∨ (available = true ∧ next false) := by
  induction st generalizing available next with
  | bind x k left right =>
    rw [checkWrite] at ok
    rcases left ok with ⟨safe, rest⟩ | ⟨fresh, rest⟩
    · by_cases used : available = true ∧ next false
      · exact .inr used
      have quiet := fun v => (right v (rest v)).resolve_right used
      exact .inl ⟨.bind safe (fun v => (quiet v).1), (quiet default).2⟩
    · exact .inr ⟨fresh, ((right default (rest default)).resolve_right (by simp)).2⟩
  | store r v =>
    rw [checkWrite] at ok
    split at ok
    · exact .inl ⟨.store r v (decide_eq_true ‹_›), ok⟩
    · exact .inr ok
  | load r => exact .inl ⟨.permit (.load r), ok⟩
  | ite _ _ _ yes no =>
    rw [checkWrite] at ok
    exact .inl ⟨.ite ((yes ok.1).resolve_right (by simp)).1
      ((no ok.2.1).resolve_right (by simp)).1, ok.2.2⟩
  | loop _ _ _ body =>
    rw [checkWrite] at ok
    exact .inl ⟨.loop (fun i v => ((body i v (ok.1 i v)).resolve_right (by simp)).1), ok.2⟩
  | _ => exact .inl ok

/-- Of two constructors in sequence, at least one can only read the kept
root. This concerns the constructors' own operations. Calls into other
contracts still require the external behavior assumptions. -/
theorem exclusive (store : Root (.value ι.ty)) {α : Ty}
    (first : Stmt Ty.denote κ α) (second : Stmt Ty.denote κ .unit)
    (allowed : Kept store (start (.bind first fun _ => second)).toUnit) :
    Stmt.Protected store.decl Read first ∨ Stmt.Protected store.decl Read second := by
  generalize eq : (start (.bind first fun _ => second)).toUnit = st at allowed
  cases allowed with
  | use =>
    have impossible : true = false := congrArg
      (fun st => match st with | .bind (.load _) _ => false | _ => true) eq
    contradiction
  | first body ok =>
    simp only [start, step, hasCode, evm_simp, Stmt.bind.injEq, Stmt.ite.injEq,
      heq_eq_eq, funext_iff, true_and, and_true, forall_const] at eq
    subst body
    rw [checkWrite] at ok
    rcases write_effect store.decl first ok with ⟨safe, _⟩ | ⟨_, rest⟩
    · exact .inl safe
    · exact .inr ((write_effect store.decl second (rest default)).resolve_right (by simp)).1

/-- The context of a kept method's source: the stored value installed. -/
def context (store : Root (.value ι.ty)) (c : Context) (s : State) : Context :=
  c.withInstalled (ι.ty.encode (s.get store.place))

/-- A kept method answers a call as its source does where the stored
value is installed. -/
theorem call (store : Root (.value ι.ty)) (static : ι.ty.dynamic = false) (m : Method ι)
    (uniform : m.Uniform) (args : Values m.params) (c : Context) (s : State) :
    (m.kept (κ := κ) store).call args c s = m.call args (context store c s) s := by
  obtain ⟨_, rel⟩ := Fn.Related.apply args (uniform Ty.denote Blank)
  have stored : ∀ st : State,
      (Stmt.ret (ι := κ) (.var (s.get store.place))).indexed.run c st =
        .ok (ι.ty.decode (ι.ty.encode (s.get store.place)), st) := by
    intro st
    rw [Ty.decode_encode _ _ (Ty.fits_of_static _ _ static)]
    rfl
  unfold Method.kept
  rw [Method.call_rewrite]
  split
  · rename_i empty
    exact Stmt.run_given rel _ c _ (by simp [empty]) s
  · exact Stmt.run_given rel _ c _ (fun _ _ => stored) s

/-- The kept constructor runs the source's, then stores what it returned. -/
theorem setup (p : Part params ι) (name : String) (static : ι.ty.dynamic = false)
    (fresh : name ≠ version.name) (separate : p.Separate name)
    (args : Values (params.map Operand.ty)) (c : Context) (s : State) :
    (Fn.apply ((p.kept name static fresh separate).setup (κ := κ)) args).indexed.run c s =
      ((Fn.apply (p.setup (κ := κ)) args).indexed.run c s).map fun r =>
        ((), r.2.set (root ι name).place r.1) := by
  change (Fn.apply (Fn.map _ (p.setup (κ := κ))) args).indexed.run c s = _
  rw [Fn.apply_map]
  simp only [Stmt.indexed, Stmt.run]
  cases (Fn.apply (p.setup (κ := κ)) args).indexed.run c s <;> rfl

/-- A successful initializer of a kept part ran the source's constructor
in the busy state and stored what it returned, which the proxy then holds. -/
theorem initialized (p : Part params ι) (name : String) (static : ι.ty.dynamic = false)
    (fresh : name ≠ version.name) (separate : p.Separate name)
    (args : Values (params.map Operand.ty)) {c : Context} {s post : State}
    (ok : (entry (κ := κ) (p.kept name static fresh separate)).call args c s = .ok ((), post)) :
    c.oracle.hasCode c.self (s.account c.self c.self) = false ∧
    s.get version.place = 0 ∧ post.get version.place = 1 ∧
    ∃ after, (Fn.apply (p.setup (κ := κ)) args).indexed.run c (s.set version.place busy) =
      .ok (post.get (root ι name).place, after) ∧
      post = completed (after.set (root ι name).place (post.get (root ι name).place)) 1 := by
  obtain ⟨code, zero, one, mid, ran, done⟩ :=
    Initializable.initialized (p.kept name static fresh separate) args ok
  refine ⟨code, zero, one, ?_⟩
  rw [setup] at ran
  generalize result :
    (Fn.apply (p.setup (κ := κ)) args).indexed.run c (s.set version.place busy) = outcome at ran
  rcases outcome with fail | ⟨value, after⟩
  · contradiction
  cases ran
  subst post
  have stored :
      (completed (after.set (root ι name).place value) 1).get (root ι name).place = value := by
    change ((after.set (root ι name).place value).set version.place
      ((1#64).setWidth 256)).get (root ι name).place = value
    rw [State.get_set_of_not_within _ _ (fun h => fresh h.2.1)]
    exact State.read_write_same _ _ _ _ _ _ (Ty.fits_of_static _ _ static)
  rw [stored]
  exact ⟨after, rfl, rfl⟩

/-- Holding the permitted responses fixed suffices, even if all other
external responses change. The policy of the contract that installs the
value sees exactly the stored one. -/
theorem frame {C : Contract} {runtime : Surface.Policy C}
    {init : Values C.ctorParams → Context → Surface} (limit : Restricted C runtime init)
    (store : Root (.value C.immutables.ty)) (m : Method C.immutables) (installed : m ∈ C.methods)
    (args : Values m.params) (c : Context) (s : State) {o o' : Oracle}
    (agree : (runtime.forCall m.sig args (context store c s)).Agree c o o') :
    (m.kept (κ := κ) store).call args (c.within o') s =
      (m.kept (κ := κ) store).call args (c.within o) s := by
  have uniform := C.uniform.methods.mem m installed
  rw [call store C.fixed m uniform, call store C.fixed m uniform]
  exact limit.frame m (List.mem_append_left _ installed) args (context store c s) agree s

/-- Setup behind a proxy depends on the responses its source constructor
may ask for, and on no other. -/
theorem init_frame (p : Part params ι) (name : String) (static : ι.ty.dynamic = false)
    (fresh : name ≠ version.name) (separate : p.Separate name)
    (args : Values (params.map Operand.ty)) (c : Context)
    (s : State) {o o' : Oracle} {surface : Surface}
    (limited : Stmt.Limited c surface (Fn.apply (p.setup (κ := κ)) args))
    (agree : surface.Agree c o o') :
    (entry (κ := κ) (p.kept name static fresh separate)).call args (c.within o') s =
      (entry (κ := κ) (p.kept name static fresh separate)).call args (c.within o) s := by
  let body := Fn.apply ((p.kept name static fresh separate).setup (κ := κ)) args
  have same : ∀ state,
      body.indexed.run (c.within o') state = body.indexed.run (c.within o) state := by
    intro state
    unfold body
    rw [setup, setup, limited.indexed.frame agree state]
  change (Fn.apply (Fn.map (fun body => (start body).toUnit)
    ((p.kept name static fresh separate).setup (κ := κ))) args).indexed.run _ _ =
      (Fn.apply (Fn.map (fun body => (start body).toUnit)
        ((p.kept name static fresh separate).setup (κ := κ))) args).indexed.run _ _
  rw [Fn.apply_map]
  change (start body.indexed).toUnit.run _ _ = (start body.indexed).toUnit.run _ _
  simp only [start, step, hasCode, evm_simp, same, Context.within_oracle, agree.2.2]
  rfl

/-- Every route behind the proxy is setup or a source method, kept. -/
theorem inventory (p : Part params ι) (name : String) (static : ι.ty.dynamic = false)
    (fresh : name ≠ version.name) (separate : p.Separate name) (m : Method .unit)
    (installed : m ∈ (hosted (p.kept name static fresh separate)).module.methods) :
    m = entry (p.kept name static fresh separate) ∨
      ∃ source ∈ p.module.methods, m = source.kept (root ι name) := by
  change m ∈ entry (p.kept name static fresh separate) ::
    p.module.methods.map (Method.kept (root ι name)) at installed
  rw [List.mem_cons, List.mem_map] at installed
  exact installed.imp_right fun ⟨source, mem, eq⟩ => ⟨source, mem, eq.symm⟩

/-- The initializer carries the claim on the stored value with those on
the version word and the proxy's slot, so every installed method is
checked against it. -/
theorem reserved (p : Part params ι) (name : String) (static : ι.ty.dynamic = false)
    (fresh : name ≠ version.name) (separate : p.Separate name) :
    (entry (κ := κ) (p.kept name static fresh separate)).claims =
      claim :: fixed ::
        { root := (root ι name).decl
          entry := Stmt.Protected (root ι name).decl (Kept (root ι name)) } :: p.claims :=
  rfl

end Omegyu.Std.Initializable.Kept
