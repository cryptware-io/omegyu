import Omegyu.Std.Security.Initializable.Config
import Omegyu.Std.Security.Initializable.Law
import Omegyu.Std.Security.Restricted.Law
import Omegyu.Logic.Policy
import Omegyu.Logic.Encoding

/-! # Running the same methods with per-instance configuration

`inventory` splits every installed route into setup or a source method.
`call` identifies the entire result, including errors, logs and effects.
`initialized` connects successful setup to the original constructor in
the busy state. Its token, feed and arithmetic premises still apply.
`frame` and `init_frame` inherit the original external call surfaces.

With passing controls, skipping the configuration write or clearing
the version broke `prepared`. Reading another namespace, using code
immutables or reversing the method filter broke `call`. Substituting
the pre-setup version broke `initialized`. Dropping the configured
addresses from the runtime or setup agreement broke `frame` or
`init_frame`. Allowing extra routes broke `inventory`. Replacing the
implementation with a single unrelated procedure broke `installed`
for Vault, AMM and Lending, each with a passing control. Checking only
the fallback in the configured context also broke `frame`.
-/

namespace Omegyu

def Context.configured (c : Context) (o : List U256) := { c with immutables := o }

theorem Context.configured_oracle (c : Context) (o : List U256) : (c.configured o).oracle = c.oracle := rfl

theorem Context.configured_toEnv (c : Context) (o : List U256) :
    (c.configured o).toEnv = c.toEnv := rfl

theorem EnvVar.eval_configured {τ : Ty} (v : EnvVar τ) (c : Context) (o : List U256) :
    v.eval (c.configured o) = v.eval c := by
  cases v <;> rfl

theorem Expr.eval_configured {τ : Ty} (e : Expr Ty.denote τ) (c : Context) (o : List U256) :
    e.eval (c.configured o) = e.eval c := by
  induction e <;> simp_all [Expr.eval, EnvVar.eval_configured, Context.configured_toEnv]

theorem Args.eval_configured : {τs : List Ty} → (xs : Args Ty.denote τs) → (c : Context) →
    (o : List U256) → xs.eval (c.configured o) = xs.eval c
  | [], _, _, _ => rfl
  | _ :: _, (x, xs), c, o => by
    simp only [Args.eval, Expr.eval_configured, Args.eval_configured xs c o]

theorem Args.values_configured : {τs : List Ty} → (xs : Args Ty.denote τs) → (c : Context) →
    (o : List U256) → xs.values (c.configured o) = xs.values c
  | [], _, _, _ => rfl
  | _ :: _, (x, xs), c, o => by
    show (do
        let v ← x.eval (c.configured o)
        let rest ← Args.values xs (c.configured o)
        pure (v, rest)) = _
    rw [Expr.eval_configured, Args.values_configured xs c o]
    rfl

theorem Args.encoded_configured {τs : List Ty} (xs : Args Ty.denote τs) (c : Context) (o : List U256) :
    xs.encoded (c.configured o) = xs.encoded c := by
  simp only [Args.encoded, Args.eval_configured, Args.values_configured]

theorem Path.eval_configured {top : Shape} : {shape : Shape} → (p : Path Ty.denote top shape) →
    (c : Context) → (o : List U256) → p.eval (c.configured o) = p.eval c
  | _, .here, _, _ => rfl
  | _, .key p k, c, o => by simp only [Path.eval, Expr.eval_configured, Path.eval_configured p c o]
  | _, .fst p, c, o => by simp only [Path.eval, Path.eval_configured p c o]
  | _, .snd p, c, o => by simp only [Path.eval, Path.eval_configured p c o]
  | _, .count p, c, o => by simp only [Path.eval, Path.eval_configured p c o]
  | _, .item p i, c, o => by simp only [Path.eval, Expr.eval_configured, Path.eval_configured p c o]
  | _, .tag p, c, o => by simp only [Path.eval, Path.eval_configured p c o]
  | _, .alt p _, c, o => by simp only [Path.eval, Path.eval_configured p c o]

theorem Ether.eval_configured {m : Mutability} (e : Ether Ty.denote m) (c : Context) (o : List U256) :
    e.eval (c.configured o) = e.eval c := by
  cases e <;> simp only [Ether.eval, Expr.eval_configured]

namespace Std.Initializable.Config

variable {C : Contract} (cfg : Config C) {τ : Ty}

private theorem paired {ts : List Ty} (args : Values ts)
    {a : Fn Ty.denote ts τ} {b : Fn Blank ts τ} {Γ : Pairs Ty.denote Blank}
    (h : Fn.Related Γ a b) : ∃ Δ, Stmt.Related Δ (Fn.apply a args) (Fn.blank b) := by
  induction ts generalizing Γ with
  | nil => exact ⟨Γ, h⟩
  | cons t ts ih =>
    obtain ⟨x, xs⟩ := args
    exact ih xs (h x ())

private theorem guard_configured {top shape : Shape} (r : Region) (name : String)
    (info : StorageInfo top) (p : Path Ty.denote top shape) (k : Stmt Ty.denote τ)
    (c : Context) (ws : List U256) (same : ∀ s, k.run c s = k.run (c.configured ws) s) :
    ∀ s, (p.protect r name info k).run c s = (p.protect r name info k).run (c.configured ws) s := by
  induction p generalizing k with
  | here => exact same
  | item p i ih =>
    apply ih
    intro s
    simp only [Stmt.run, Path.eval, Path.eval_configured, Expr.eval_configured, same]
  | key _ _ ih | fst _ ih | snd _ ih | count _ ih | tag _ ih | alt _ _ ih => exact ih k same

private theorem equivalent {Γ : Pairs Ty.denote Blank}
    {st : Stmt Ty.denote τ} {blank : Stmt Blank τ} (rel : Stmt.Related Γ st blank)
    (read : (t : Ty) → Stmt Ty.denote t) (c : Context) (ws : List U256)
    (valid : ∀ t ∈ Stmt.gather Stmt.requested blank, ∀ s,
      (read t).indexed.run c s = .ok (t.decode ws, s)) :
    ∀ s, (rewriteImage read st).indexed.run c s = st.indexed.run (c.configured ws) s := by
  induction rel with
  | bind _ _ lhs rhs =>
    have l := lhs (fun t mem => valid t (List.mem_append_left _ mem))
    have r := fun x => rhs x () (fun t mem => valid t (List.mem_append_right _ mem))
    intro s
    simp only [rewriteImage, Stmt.indexed, Stmt.run, l, r]
  | ite _ _ _ lhs rhs =>
    have l := lhs (fun t mem => valid t (List.mem_append_left _ mem))
    have r := rhs (fun t mem => valid t (List.mem_append_right _ mem))
    intro s
    simp only [rewriteImage, Stmt.indexed, Stmt.run, Expr.eval_configured, l, r]
  | loop _ _ _ ih =>
    have step := fun i v => ih i () v () valid
    intro s
    simp only [rewriteImage, Stmt.indexed, Stmt.run, Expr.eval_configured, step]
  | immutable => exact valid _ (.head _)
  | load | store =>
    simp only [rewriteImage, Stmt.indexed, Ref.protect]
    apply guard_configured
    intro s
    simp only [Stmt.run, Path.eval_configured, Expr.eval_configured]
  | _ =>
    intro s
    simp only [rewriteImage, Stmt.indexed, Stmt.run, Expr.eval_configured, Args.encoded_configured,
      Ether.eval_configured, Args.values_configured,
      Context.configured_toEnv, Context.configured_oracle] <;> rfl

private theorem unchanged (st : Stmt Ty.denote τ) : rewriteImage Stmt.immutable st = st := by
  induction st <;> simp_all [rewriteImage]

def context (c : Context) (s : State) : Context :=
  c.configured (C.ctorResult.encode (s.get cfg.root.place))

theorem call (m : Method) (installed : m ∈ C.methods) (args : Values m.params)
    (c : Context) (s : State) :
    (cfg.route m).call args c s = m.call args (cfg.context c s) s := by
  obtain ⟨_, rel⟩ := paired args (C.uniform.methods.mem m installed Ty.denote Blank)
  have only : ∀ t ∈ Stmt.gather Stmt.requested (Fn.blank m.body), t = C.ctorResult := by
    intro t mem
    apply List.mem_singleton.mp
    exact C.bound.2 (List.mem_flatMap.mpr ⟨m, List.mem_append_left _ installed, mem⟩)
  unfold route
  rw [Method.call_around]
  unfold context Method.call
  split
  · rename_i empty
    have eq := equivalent rel Stmt.immutable c (C.ctorResult.encode (s.get cfg.root.place))
      (by simp [empty]) s
    rw [unchanged] at eq
    cases h : m.mutability <;> exact eq
  · have eq := equivalent rel (snapshot (σ := C.ctorResult) (s.get cfg.root.place))
      c (C.ctorResult.encode (s.get cfg.root.place)) (by
        intro t mem st
        cases only t mem
        simp only [snapshot, ↓reduceDIte, Stmt.indexed, Stmt.run, Expr.eval,
          Ty.decode_encode _ _ (Ty.fits_of_static _ _ C.fixed)]
        rfl) s
    cases h : m.mutability <;> exact eq

variable {init runtime} (limit : Restricted C runtime init)

private theorem invoke_vars {ts : List Ty} (f : Fn Ty.denote ts τ) (args : Values ts)
    (c : Context) (s : State) :
    (invoke f (Values.vars args)).indexed.run c s = (Fn.apply f args).indexed.run c s := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨x, xs⟩ := args
    exact ih (f x) xs

theorem prepared (args : Values C.ctorParams) (c : Context) (s : State) :
    prepare c args s (cfg.part limit) =
      ((Fn.apply C.ctor args).indexed.run c s).map fun r => r.2.set cfg.root.place r.1 := by
  simp only [prepare, Part.invoke, part, Curried.apply_ofArgs]
  simp only [setup, evm_simp, invoke_vars]
  cases (Fn.apply C.ctor args).indexed.run c s <;> rfl

theorem initialized (args : Values C.ctorParams) {c : Context} {s post : State}
    (ok : (cfg.plan limit).entry.call args c s = .ok ((), post)) :
    c.oracle.hasCode c.self (s.account c.self c.self) = false ∧
    s.get version.place = 0 ∧ post.get version.place = 1 ∧
    ∃ after, (Fn.apply C.ctor args).indexed.run c (s.set version.place busy) =
      .ok (post.get cfg.root.place, after) ∧
      post = completed (after.set cfg.root.place (post.get cfg.root.place)) 1 := by
  obtain ⟨fresh, zero, one, mid, ran, done⟩ :=
    Initializable.initialized (cfg.plan limit) args ok
  refine ⟨fresh, zero, one, ?_⟩
  simp only [plan, List.foldlM_cons, List.foldlM_nil, bind_pure] at ran
  rw [prepared] at ran
  generalize result : (Fn.apply C.ctor args).indexed.run c (s.set version.place busy) = outcome at ran
  rcases outcome with fail | ⟨value, after⟩
  · contradiction
  cases ran
  subst post
  have stored : (completed (after.set cfg.root.place value) 1).get cfg.root.place = value := by
    change ((after.set cfg.root.place value).set version.place ((1#64).setWidth 256)).get
      cfg.root.place = value
    rw [State.get_set_of_not_within _ _ (fun h => cfg.fresh h.2.1)]
    exact State.read_write_same _ _ _ _ _ _ (Ty.fits_of_static _ _ C.fixed)
  rw [stored]
  exact ⟨after, rfl, rfl⟩

include limit in
/-- Holding the permitted responses fixed suffices, even if all other
external responses change. The policy sees exactly the configured addresses. -/
theorem frame (m : Method) (installed : m ∈ C.methods) (args : Values m.params)
    (c : Context) (s : State) {o o' : Oracle}
    (agree : (runtime.forCall m.sig args (cfg.context c s)).Agree c o o') :
    (cfg.route m).call args (c.within o') s = (cfg.route m).call args (c.within o) s := by
  rw [cfg.call m installed, cfg.call m installed]
  exact limit.frame m (List.mem_append_left _ installed) args (cfg.context c s) agree s

theorem init_frame (args : Values C.ctorParams) (c : Context) (s : State) {o o' : Oracle}
    (agree : (init args c).Agree c o o') :
    (cfg.plan limit).entry.call args (c.within o') s = (cfg.plan limit).entry.call args (c.within o) s := by
  let f := fun xs : Args Ty.denote C.ctorParams => start (run xs (cfg.plan limit).parts).toUnit
  let st := Fn.apply (Handler.toUnitFn (Handler.ofArgs f)) args
  change st.indexed.run _ _ = st.indexed.run _ _
  unfold st
  rw [Initializable.applied]
  let body := (run (Values.vars args) (cfg.plan limit).parts).toUnit
  have same : ∀ state, body.indexed.run (c.within o') state = body.indexed.run (c.within o) state := by
    intro state
    unfold body
    rw [scheduled, scheduled]
    simp only [plan, List.foldlM_cons, List.foldlM_nil, prepared, limit.init_frame args c agree]
  change (start body.indexed).toUnit.run _ _ = (start body.indexed).toUnit.run _ _
  simp only [start, step, hasCode, evm_simp, same, Context.within_oracle, agree.2.2]
  rfl

theorem inventory {target : Contract} (checked : cfg.Installed limit target)
    (m : Method) (installed : m ∈ target.entries) :
    m = (cfg.plan limit).entry ∨ ∃ source ∈ C.methods, m = cfg.route source := by
  rw [checked.entries, List.mem_cons, List.mem_map] at installed
  exact installed.imp_right fun ⟨source, mem, eq⟩ => ⟨source, mem, eq.symm⟩

end Std.Initializable.Config
end Omegyu
