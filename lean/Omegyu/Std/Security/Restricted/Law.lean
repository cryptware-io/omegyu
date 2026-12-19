import Omegyu.Std.Security.Restricted
import Omegyu.Logic.Frame

/-!
# External effects of restricted contracts

Given the same account code presence, the oracles may disagree on
calls to every other address, selector or value, and
on all deployment and delegation requests. At permitted destinations they
agree for the same gas request, including explicit caps. This equality includes failures,
callback effects, logs, storage and return values.

With a passing control, admitting an arbitrary value as zero broke
`known` and `frame`. Checking only one continuation argument broke
`frame`. Vault's installed surface tests also reject a changed target.
Authorizing the zero address in place of the actual static target
broke `readAt` and `read_allowed`. Requiring agreement for address zero
in place of the destination broke `frame`. Assuming agreement only at
uncapped gas broke the typed and static cases of `frame` independently.
Changing the hash address to 3 or adding a static call to Delegation's
constructor failed `Contract.restrict`. Returning the fallback on a match
broke `override`. Denying every unmatched call broke `otherwise`. Requiring
agreement only on the fallback broke `Restricted.frame`. All controls passed.
-/

namespace Omegyu

namespace Surface.Policy

variable {C : Contract} (p : Policy C) (c : Context)

/-- An installed rule wins regardless of its position or the fallback.
It receives the same context and the arguments of this invocation. -/
theorem override (r : Rule C Context) (member : r ∈ p.rules) (args : Values r.sig.params) :
    p.forCall r.sig args c = Values.apply (r.allow c) args := by
  obtain ⟨fallback, rules, distinct⟩ := p
  change Rule.select _ _ _ fallback rules = _
  change r ∈ rules at member
  induction rules with
  | nil => cases member
  | cons head rest ih =>
    obtain ⟨fresh, others⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp member with rfl | later
    · simp [Rule.select]
    · have different : r.sig ≠ head.sig := fun eq =>
        fresh (List.mem_map.mpr ⟨r, later, eq⟩)
      rw [Rule.select, dite_eq_right different]
      exact ih others later

/-- Without an override the general policy is the entire permission. -/
theorem otherwise (sig : Sig) (args : Values sig.params)
    (absent : sig ∉ p.rules.map Rule.sig) :
    p.forCall sig args c = p.fallback c := by
  unfold forCall
  revert absent
  induction p.rules with
  | nil => exact fun _ => rfl
  | cons head rest ih =>
    intro absent
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    rw [Rule.select, dite_eq_right absent.1]
    exact ih absent.2

end Surface.Policy

def Surface.Agree (surface : Surface) (c : Context) (o o' : Oracle) : Prop :=
  (∀ to value sig, surface.methodsAllowed to value sig → ∀ gas words s,
    o'.respond ⟨c.toEnv, gas⟩ ⟨to, value, .method sig words⟩ s =
      o.respond ⟨c.toEnv, gas⟩ ⟨to, value, .method sig words⟩ s) ∧
  (∀ to, surface.reads to → ∀ gas data s,
    o'.staticCall ⟨c.toEnv, gas⟩ to data s = o.staticCall ⟨c.toEnv, gas⟩ to data s) ∧
  o'.hasCode = o.hasCode

/-- Inversion for a selector-free read at a computed destination. -/
theorem Stmt.Limited.read_allowed {ι : Operand} {c : Context} {surface : Surface}
    {target : Expr Ty.denote .address} {data : Expr Ty.denote .bytes}
    {gas : CallGas} (limited : Limited (ι := ι) c surface (.staticCall (target, data, ()) gas))
    {to : Address} (dest : target.eval c = .ok to) : surface.reads to := by
  let check : {τ : Ty} → Stmt Ty.denote ι τ → Prop
    | _, .staticCall xs _ => ∀ a, xs.1.eval c = .ok a → surface.reads a
    | _, _ => True
  have checked {τ : Ty} {st : Stmt Ty.denote ι τ} (law : Limited c surface st) : check st := by
    cases law <;> first | exact True.intro | assumption
  exact checked limited to dest

theorem Stmt.Limited.frame {ι : Operand} {c : Context} {surface : Surface} {o o' : Oracle}
    {τ : Ty} {st : Stmt Ty.denote ι τ} (limited : Limited c surface st)
    (agree : surface.Agree c o o') :
    ∀ s, st.run (c.within o') s = st.run (c.within o) s := by
  induction limited with
  | image _ ih => exact ih
  | bind _ _ first rest =>
    intro s
    simp only [run, first, rest]
  | ite _ _ onTrue onFalse =>
    intro s
    simp only [run, Expr.eval_within, onTrue, onFalse]
  | @loop σ n init body _ each =>
    intro s
    simp only [run, Expr.eval_within, each]
  | @call gas target sig ether xs allowed =>
    intro s
    simp only [run, Expr.eval_within, Args.encoded_within, Ether.eval_within,
      Context.within_oracle, Context.within_toEnv]
    cases ht : target.eval c with
    | error _ => rfl
    | ok to =>
      cases hv : ether.eval c with
      | error _ => rfl
      | ok value =>
        simp only [Except.ok_bind, agree.1 to value sig (allowed to value ht hv) gas]
  | @staticCall gas target data allowed =>
    intro s
    simp only [run, Args.values, Expr.eval_within, Context.within_oracle, Context.within_toEnv]
    cases ht : target.eval c with
    | error _ => rfl
    | ok to =>
      cases data.eval c <;> simp only [Except.ok_bind, Except.error_bind,
        Except.pure_eq, agree.2.1 to (allowed to ht) gas]
  | ret | load | store | emit | revert | balance =>
    intro s
    simp only [run, Expr.eval_within, Args.encoded_within, Args.values_within, Path.eval_within] <;> rfl
  | hasCode _ =>
    intro s
    simp only [run, Expr.eval_within, Context.within_oracle, Context.within_toEnv, agree.2.2]
  | panic | calldata | immutable => intro s; rfl


theorem Stmt.Limited.indexed {ι : Operand} {x : Stmt Ty.denote ι τ}
    (h : Stmt.Limited c surface x) :
    Stmt.Limited c surface x.indexed := by
  induction h with
  | bind _ _ a b => exact .bind a b
  | image _ a => exact .image a
  | ite _ _ a b => exact .ite a b
  | loop _ body => exact .loop body
  | load r =>
    exact r.path.protect_preserves r.region r.name r.info (P := Stmt.Limited c surface)
      (.load r) fun _ _ k => .bind (.load _) fun _ => .ite k (.panic 0x32)
  | store r v =>
    exact r.path.protect_preserves r.region r.name r.info (P := Stmt.Limited c surface)
      (.store r v) fun _ _ k => .bind (.load _) fun _ => .ite k (.panic 0x32)
  | _ => simp only [Stmt.indexed]; constructor <;> assumption

namespace Restricted

variable {C : Contract} {init runtime} (proof : Restricted C runtime init)
include proof

theorem init_frame (args : Values C.ctorParams) (c : Context) {o o' : Oracle}
    (agree : (init args c).Agree c o o') (s : State) :
    (Fn.apply C.ctor args).indexed.run (c.within o') s = (Fn.apply C.ctor args).indexed.run (c.within o) s :=
  (proof.constructor args c).indexed.frame agree s

theorem frame (m : Method C.immutables) (installed : m ∈ C.entries) (args : Values m.params)
    (c : Context) {o o' : Oracle} (agree : (runtime.forCall m.sig args c).Agree c o o') (s : State) :
    m.call args (c.within o') s = m.call args (c.within o) s :=
  ((proof.entries c).mem m installed args).indexed.frame agree s

end Restricted
end Omegyu
