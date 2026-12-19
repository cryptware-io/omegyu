import Omegyu.Dsl.Interface
import Omegyu.Logic.Policy

/-!
# Laws of methods from signatures and methods from methods

What each function of `Omegyu/Lang/Derive.lean` and `Omegyu/Dsl/Interface.lean`
does to a call, stated about `Method.call`; how they lift over a module;
and when some methods implement an interface: the methods built from
handlers for it, which have exactly its signatures, a module with others
appended on either side, under a policy, deployed, and with a change made
to the methods an interface names.  A module claims the interfaces it was
built for, and a contract deployed from it declares those.

Changes to the definitions that these proofs reject, each made and undone
on 2026-12-13:

| Change | Rejected by |
|---|---|
| `Method.rewrite` keeps the body as it was | `call_rewrite`, `around_eq_rewrite` |
| `Method.guard` drops the check | `Method.call_guard` |
| `Method.withParam` drops the code that consumes the parameter | `Method.call_withParam` |
| `Method.makePayable` keeps the method nonpayable | `Method.payable_makePayable` |
| `Method.on` changes the methods outside the interface too | `on_of_not_mem`, `find?_mapOn` |
| `Module.select` keeps no method | `Module.select_implements` |
| `Module.reject` keeps every method | `Module.reject_apart` |
| `Interface.Handlers.methods` drops every handler | `Handlers.methods_implements`, `sigs_methods` |
| `Interface.Handlers.methods` puts the first handler last | `Handlers.sigs_methods` |
| `Sig.implement` drops the parameters' names | `Handlers.sigs_methods`, `methods_implements` |
| `Sig.reaches` compares names only | `Handlers.methods_implements` |
| `Interface.Handlers.module` claims no interface | `Handlers.interfaces_module` |
| `Module.deployed` declares no interface | `Module.interfaces_deployed` |
| `Code.discard` drops the statement | `Code.discard_stmt` |

Replaying the deployment laws with inferred constructor arguments
rejected an omitted interface in `interfaces_deployed` and a deployment
of the empty module in `implements_deployed`. The unchanged copy passed.

`Fn.extend` has one implementation up to its type: the only expression
of the added parameter's type is its variable, and the only arguments are
the function's own, so no mutation that type-checks changes it.  Swapping
the methods of `Module` append is rejected first by `Module.all_append`
(`Omegyu/Logic/Policy.lean`), before `implements_append_left` is checked.
-/

namespace Omegyu

variable {ι κ : Operand}

attribute [evm_simp] Sig.implement Sig.body Sig.Out.fn
  -- A signature written out is the function of the language it stands for.
  Action.Signed.fn Operand.Returns.stmt Operand.Arrows.fn Operand.arrows.fn Curried.fn

/-- Code that runs a statement and drops its value, by Lean's `discard`, is
the statement run for what it does: `discard <| token.transfer to amount`
is the call a handle that returned nothing would make. -/
theorem Code.discard_stmt {V : Ty → Type} {τ : Ty} (s : Stmt V ι τ) :
    Functor.discard (Code.stmt s) = Code.discard s := rfl

/-! ## Calls -/

namespace Values

/-- The arguments of a method seen as values again. -/
theorem vars_values {τs : List Ty} (args : Values τs) (c : Context) :
    (Values.vars args).values c = .ok args := by
  induction τs with
  | nil => rfl
  | cons τ τs ih =>
    obtain ⟨x, xs⟩ := args
    simp only [vars, Args.values, Expr.eval, ih]
    rfl

end Values

namespace Fn

/-- A function whose statement is changed by a function of its arguments
runs the change, given the arguments as variables. -/
theorem apply_mapArgs {result result' : Ty} :
    {params : List Ty} →
      (f : Args Ty.denote params → Stmt Ty.denote ι result → Stmt Ty.denote κ result') →
      (body : Fn Ty.denote ι params result) → (args : Values params) →
        apply (mapArgs f body) args = f (Values.vars args) (apply body args)
  | [], _, _, _ => rfl
  | _ :: _, f, body, (x, xs) => apply_mapArgs (fun xs => f (.var x, xs)) (body x) xs

/-- A function with one more parameter runs the change, given the
arguments and the last one as variables. -/
theorem apply_extend {τ result result' : Ty} :
    {params : List Ty} →
      (f : Args Ty.denote params → Expr Ty.denote τ → Stmt Ty.denote ι result →
        Stmt Ty.denote ι result') →
      (body : Fn Ty.denote ι params result) → (args : Values params) → (x : τ.denote) →
        apply (extend f body) (args.snoc x) = f (Values.vars args) (.var x) (apply body args)
  | [], _, _, _, _ => rfl
  | _ :: _, f, body, (y, ys), x => apply_extend (fun xs => f (.var y, xs)) (body y) ys x

/-- A change blind to the arguments is the change of every statement. -/
theorem mapArgs_const {V : Ty → Type} {result result' : Ty}
    (f : Stmt V ι result → Stmt V κ result') :
    {params : List Ty} → (body : Fn V ι params result) → mapArgs (fun _ => f) body = map f body
  | [], _ => rfl
  | _ :: _, body => funext fun x => mapArgs_const f (body x)

end Fn

namespace Method

/-- A method with its statement changed runs the change of its statement,
which sees the arguments. -/
theorem call_rewrite (m : Method ι)
    (f : {V : Ty → Type} → Args V m.params → Stmt V ι m.result → Stmt V κ m.result)
    (quiet : m.mutability = .view → ∀ xs st, Stmt.ReadOnly st →
      Stmt.ReadOnly (f (V := Ty.denote) xs st))
    (args : Values m.params) (c : Context) (s : State) :
    (m.rewrite f quiet).call args c s = (f (Values.vars args) (Fn.apply m.body args)).indexed.run c s :=
  congrArg (fun x => Stmt.run (Stmt.indexed x) c s) (Fn.apply_mapArgs _ _ args)

/-- A method where another value is installed runs its statement with each
read of the installed value replaced. `Omegyu/Logic/Given.lean` says what
that does. -/
theorem call_given (m : Method ι) (read : {V : Ty → Type} → Stmt V κ ι.ty)
    (quiet : Stmt.ReadOnly (read (V := Ty.denote))) (args : Values m.params) (c : Context)
    (s : State) :
    (m.given read quiet).call args c s = ((Fn.apply m.body args).given read).indexed.run c s :=
  call_rewrite m _ _ args c s

/-- A method with one more parameter runs the change of its statement,
which sees the arguments and the last one. -/
theorem call_extend (m : Method ι) (τ : Ty)
    (f : {V : Ty → Type} → Args V m.params → Expr V τ → Stmt V ι m.result → Stmt V ι m.result)
    (quiet : m.mutability = .view → ∀ xs x st, Stmt.ReadOnly st →
      Stmt.ReadOnly (f (V := Ty.denote) xs x st))
    (args : Values m.params) (x : τ.denote) (c : Context) (s : State) :
    (m.extend τ f quiet).call (args.snoc x) c s =
      (f (Values.vars args) (.var x) (Fn.apply m.body args)).indexed.run c s :=
  congrArg (fun x => Stmt.run (Stmt.indexed x) c s) (Fn.apply_extend _ _ args x)

/-- A guarded method runs its check of the arguments, then its body. -/
theorem call_guard (m : Method ι) (check : {V : Ty → Type} → Args V m.params → Code V ι Unit)
    (quiet : m.mutability = .view → ∀ xs, (check (V := Ty.denote) xs).Quiet)
    (args : Values m.params) (c : Context) (s : State) :
    (m.guard check quiet).call args c s =
      (check (Values.vars args) m.result fun _ => Fn.apply m.body args).indexed.run c s :=
  call_rewrite m _ _ args c s

/-- A method with a parameter added runs the code that consumes it, which
sees the arguments, then its body with the arguments before it. -/
theorem call_withParam (m : Method ι) (τ : Ty)
    (consume : {V : Ty → Type} → Args V m.params → Expr V τ → Code V ι Unit)
    (quiet : m.mutability = .view → ∀ xs x, (consume (V := Ty.denote) xs x).Quiet)
    (args : Values m.params) (x : τ.denote) (c : Context) (s : State) :
    (m.withParam τ consume quiet).call (args.snoc x) c s =
      (consume (Values.vars args) (.var x) m.result fun _ => Fn.apply m.body args).indexed.run c s :=
  call_extend m τ _ _ args x c s

/-- A method renamed runs as it did. -/
theorem call_rename (name : String) (m : Method ι) (args : Values m.params) (c : Context)
    (s : State) : (m.rename name).call args c s = m.call args c s := rfl

/-- A method made payable runs as it did; it takes ether. -/
theorem call_makePayable (m : Method ι) (writes : m.mutability ≠ .view) (args : Values m.params)
    (c : Context) (s : State) : (m.makePayable writes).call args c s = m.call args c s := rfl

theorem payable_makePayable (m : Method ι) (writes : m.mutability ≠ .view) :
    (m.makePayable writes).payable = true := rfl

/-- A policy is a change of statements blind to the arguments. -/
theorem around_eq_rewrite (p : Policy ι) (m : Method ι) :
    m.around p = { (m.rewrite (fun _ st => (p.wrap m.mutability).apply st)
      (fun view _ st holds => by rw [view]; exact p.quiet st holds)) with claims := m.claims ++ p.claims } := by
  obtain ⟨name, params, result, mutability, body, reads, names, claims⟩ := m
  simp only [around, rewrite, Method.mk.injEq, true_and, and_true]
  refine heq_of_eq ?_
  funext V
  exact (Fn.mapArgs_const _ _).symm

/-- A function from methods to methods keeps a method's signature when it
keeps its name, parameters, result and mutability. -/
theorem sig_rewrite (m : Method ι)
    (f : {V : Ty → Type} → Args V m.params → Stmt V ι m.result → Stmt V κ m.result)
    (quiet : m.mutability = .view → ∀ xs st, Stmt.ReadOnly st →
      Stmt.ReadOnly (f (V := Ty.denote) xs st)) :
    (m.rewrite f quiet).sig = m.sig := rfl

/-- A method keeps its signature where another value is installed. -/
theorem sig_given (m : Method ι) (read : {V : Ty → Type} → Stmt V κ ι.ty)
    (quiet : Stmt.ReadOnly (read (V := Ty.denote))) : (m.given read quiet).sig = m.sig := rfl

theorem sig_guard (m : Method ι) (check : {V : Ty → Type} → Args V m.params → Code V ι Unit)
    (quiet : m.mutability = .view → ∀ xs, (check (V := Ty.denote) xs).Quiet) :
    (m.guard check quiet).sig = m.sig := rfl

theorem sig_around (p : Policy ι) (m : Method ι) : (m.around p).sig = m.sig := rfl

/-- The change made to the methods an interface names is made to a method
the interface names. -/
theorem on_of_mem {I : Interface} {f : Method ι → Method ι} {m : Method ι} (named : m.sig ∈ I) :
    m.on I f = f m := by simp [on, named]

theorem on_of_not_mem {I : Interface} {f : Method ι → Method ι} {m : Method ι} (other : m.sig ∉ I) :
    m.on I f = m := by simp [on, other]

end Method

/-! ## Modules -/

namespace Module

/-- What holds of every method of a module with a change made to every
method is what holds of every method changed. -/
theorem all_mapMethods {P : Method ι → Prop} {f : Method ι → Method ι} {M : Module ι} :
    (M.mapMethods f).All P ↔ M.All (fun m => P (f m)) := by
  show (∀ m ∈ M.methods.map f, P m) ↔ _
  simp only [List.forall_mem_map]
  rfl

/-- What holds of every method guarded holds of every method of the module
guarded. -/
theorem all_guard {P : Method ι → Prop}
    {check : (m : Method ι) → {V : Ty → Type} → Args V m.params → Code V ι Unit}
    {quiet : ∀ m, m.mutability = .view → ∀ xs, (check m (V := Ty.denote) xs).Quiet}
    {M : Module ι} (each : ∀ m ∈ M.methods, P (m.guard (check m) (quiet m))) :
    (M.guard check quiet).All P :=
  all_mapMethods.mpr each

/-- What holds of every method with the parameter added holds of every
method of the module with it. -/
theorem all_withParam {P : Method ι → Prop} {τ : Ty}
    {consume : (m : Method ι) → {V : Ty → Type} → Args V m.params → Expr V τ → Code V ι Unit}
    {quiet : ∀ m, m.mutability = .view → ∀ xs x, (consume m (V := Ty.denote) xs x).Quiet}
    {M : Module ι} (each : ∀ m ∈ M.methods, P (m.withParam τ (consume m) (quiet m))) :
    (M.withParam τ consume quiet).All P :=
  all_mapMethods.mpr each

end Module

/-! ## Implementing an interface -/

namespace Interface

theorem ImplementedBy.answered {I : Interface} {methods : List (Method ι)} :
    I.ImplementedBy methods → ∀ sig ∈ I, sig.AnsweredBy methods := by
  induction I with
  | nil => intro _ _ mem; cases mem
  | cons first rest ih =>
    intro ⟨answered, others⟩ sig mem
    cases mem with
    | head => exact answered
    | tail _ mem => exact ih others sig mem

theorem ImplementedBy.of_answered {I : Interface} {methods : List (Method ι)} :
    (∀ sig ∈ I, sig.AnsweredBy methods) → I.ImplementedBy methods := by
  induction I with
  | nil => intro _; trivial
  | cons first rest ih =>
    intro each
    exact ⟨each first List.mem_cons_self, ih fun sig mem => each sig (List.mem_cons_of_mem _ mem)⟩

/-- Some methods implement an interface exactly when they answer each of
its signatures. -/
theorem implementedBy_iff {I : Interface} {methods : List (Method ι)} :
    I.ImplementedBy methods ↔ ∀ sig ∈ I, sig.AnsweredBy methods :=
  ⟨ImplementedBy.answered, ImplementedBy.of_answered⟩

/-- Methods that implement two interfaces implement both together. -/
theorem ImplementedBy.append {I J : Interface} {methods : List (Method ι)}
    (left : I.ImplementedBy methods) (right : J.ImplementedBy methods) :
    (I ++ J).ImplementedBy methods :=
  .of_answered fun sig mem => (List.mem_append.mp mem).elim (left.answered sig) (right.answered sig)

/-- Methods appended after some that implement an interface do not change
what answers it. -/
theorem ImplementedBy.append_left {I : Interface} {A : List (Method ι)}
    (implements : I.ImplementedBy A) (B : List (Method ι)) : I.ImplementedBy (A ++ B) :=
  .of_answered fun sig mem => by
    have answered := implements.answered sig mem
    unfold Sig.AnsweredBy at answered ⊢
    cases found : A.find? sig.reaches with
    | none => rw [found] at answered; cases answered
    | some m =>
      rw [found] at answered
      simp only [List.find?_append, found, Option.some_or]
      exact answered

/-- Methods put before some that implement an interface keep it
implemented when none of them answers a signature of it otherwise. -/
theorem ImplementedBy.append_right {I : Interface} {A B : List (Method ι)}
    (respects : I.RespectedBy A) (implements : I.ImplementedBy B) : I.ImplementedBy (A ++ B) :=
  .of_answered fun sig mem => by
    unfold Sig.AnsweredBy
    rw [List.find?_append]
    cases found : A.find? sig.reaches with
    | none => exact implements.answered sig mem
    | some m => exact congrArg some (respects sig mem m (found ▸ rfl))

private theorem reaches_implement (sig : Sig) (h : sig.Handler ι)
    (reads : sig.mutability = .view → Fn.All Stmt.ReadOnly (sig.body h (V := Ty.denote))) :
    sig.reaches (sig.implement h reads) = true := by
  simp [Sig.reaches, Sig.implement]

/-- The methods of handlers for an interface implement it, when no two of
its signatures share a name and parameter types. -/
theorem Handlers.methods_implements : {I : Interface} → (hs : I.Handlers ι) → (reads : hs.Reads) →
    I.Distinct → I.ImplementedBy (hs.methods reads)
  | _, .nil, _, _ => trivial
  | _, .cons sig h rest, reads, distinct => by
    have ⟨fresh, others⟩ := List.nodup_cons.mp distinct
    refine ⟨?_, .of_answered fun other mem => ?_⟩
    · simp only [Sig.AnsweredBy, Handlers.methods, List.find?_cons, reaches_implement,
        Option.map_some]
      rfl
    · have apart : other.reaches (sig.implement h (And.left reads)) = false := by
        simp only [Sig.reaches, Sig.implement]
        apply decide_eq_false
        intro ⟨name, params⟩
        exact fresh (List.mem_map.mpr ⟨other, mem, by simp [name, params]⟩)
      have answered := (methods_implements rest (And.right reads) others).answered other mem
      simp only [Sig.AnsweredBy, Handlers.methods, List.find?_cons, apart] at answered ⊢
      exact answered

/-- The methods of handlers for an interface have exactly its signatures,
in its order, parameters' names included: a contract built from them has
the interface's methods and no other. -/
theorem Handlers.sigs_methods : {I : Interface} → (hs : I.Handlers ι) → (reads : hs.Reads) →
    (hs.methods reads).map Method.sig = I
  | _, .nil, _ => rfl
  | _, .cons sig h rest, reads => by
    simp only [Handlers.methods, List.map_cons, sigs_methods rest (And.right reads)]
    rfl

/-- Methods that conform to some interfaces implement each of them. -/
theorem Conform.implemented {methods : List (Method ι)} {I : Interface} :
    {Is : List Interface} → Conform Is methods → I ∈ Is → I.ImplementedBy methods
  | [], _, mem => nomatch mem
  | _ :: _, ⟨first, _⟩, .head _ => first
  | _ :: _, ⟨_, rest⟩, .tail _ mem => Conform.implemented rest mem

/-- The part of a contract that handlers for an interface are implements
it. -/
theorem Handlers.module_implements {I : Interface} (hs : I.Handlers ι) (reads : hs.Reads)
    (distinct : I.Distinct) : I.ImplementedBy (hs.module reads).methods :=
  methods_implements hs reads distinct

/-- The part of a contract that handlers for an interface are claims that
interface and no other. -/
theorem Handlers.interfaces_module {I : Interface} (hs : I.Handlers ι) (reads : hs.Reads) :
    (hs.module reads).interfaces = [I] := rfl

end Interface

namespace Module

/-- A module with another appended implements what it implements. -/
theorem implements_append_left {I : Interface} {A : Module ι}
    (implements : I.ImplementedBy A.methods) (B : Module ι) : I.ImplementedBy (A ++ B).methods :=
  implements.append_left B.methods

/-- A module with another put before it implements what it implements, when
the other answers none of its signatures otherwise. -/
theorem implements_append_right {I : Interface} {A B : Module ι}
    (respects : I.RespectedBy A.methods) (implements : I.ImplementedBy B.methods) :
    I.ImplementedBy (A ++ B).methods :=
  implements.append_right respects

/-- A module under a policy implements what it implements. -/
theorem implements_around {I : Interface} {M : Module ι} (p : Policy ι)
    (implements : I.ImplementedBy M.methods) : I.ImplementedBy (M.around p).methods :=
  implements.map (f := (·.around p)) fun _ => rfl

section Deployed

variable (M : Module ι) (name : String)
  {ctorParams : List Operand} {result : Operand} {R : (Ty → Type) → Type}
  {F : Operand → (Ty → Type) → Type} {returns : result.Returns R}
  {arrows : ∀ κ, Operand.Arrows ctorParams (fun V => Code V κ (R V)) (F κ)}
  (ctor : {κ : Operand} → {V : Ty → Type} →
    Action.Signed V (F κ V) κ ctorParams result returns (arrows κ))
  (installs : result = ι) (ctorPayable : Bool)
  (receive : Option (Receiver ι)) (declared : Declared) (fixed : result.ty.dynamic = false)
  (layout : Layout.For
    (gathered Stmt.touched (Action.Signed.fn (ι := .unit) ctor) (entered M.methods receive))
    (gathered Stmt.pins (Action.Signed.fn (ι := .unit) ctor) (entered M.methods receive)))
  (emits : declared.Emits
    (gathered Stmt.emitted (Action.Signed.fn (ι := .unit) ctor) (entered M.methods receive)))
  (raises : declared.Raises
    (gathered Stmt.raised (Action.Signed.fn (ι := .unit) ctor) (entered M.methods receive)))
  (conforms : Interface.Conform M.interfaces M.methods)
  (uniform : UniformBodies (Action.Signed.fn (ι := .unit) ctor) M.methods receive)
  (ownership : Ownership (Action.Signed.fn (ι := .unit) ctor) (entered M.methods receive))

/-- A module deployed implements what it implements. -/
theorem implements_deployed {I : Interface} (implements : I.ImplementedBy M.methods) :
    I.ImplementedBy (M.deployed name ctor installs ctorPayable receive declared fixed layout emits
      raises conforms uniform ownership).methods :=
  implements

/-- A module deployed declares the interfaces it was built to implement,
and no other. -/
theorem interfaces_deployed :
    (M.deployed name ctor installs ctorPayable receive declared fixed layout emits raises
      conforms uniform ownership).interfaces = M.interfaces :=
  rfl

end Deployed

private theorem find?_map_on {I : Interface} {f : Method ι → Method ι}
    (keeps : ∀ m, (f m).name = m.name ∧ (f m).params = m.params) (sig : Sig)
    (methods : List (Method ι)) :
    (methods.map (Method.on I f)).find? sig.reaches =
      (methods.find? sig.reaches).map (Method.on I f) := by
  rw [List.find?_map]
  congr 2
  funext m
  show sig.reaches (Method.on I f m) = sig.reaches m
  unfold Method.on
  split <;> simp [Sig.reaches, (keeps m).1, (keeps m).2]

/-- A call through a signature that a module answers reaches, in the module
changed on an interface, the method it reached, changed when the interface
names the signature. -/
theorem find?_mapOn {I : Interface} {f : Method ι → Method ι}
    (keeps : ∀ m, (f m).name = m.name ∧ (f m).params = m.params) {M : Module ι}
    (implemented : I.ImplementedBy M.methods) {sig : Sig} (answered : sig.AnsweredBy M.methods) :
    (M.mapOn I f implemented).methods.find? sig.reaches =
      (M.methods.find? sig.reaches).map (if sig ∈ I then f else id) := by
  show (M.methods.map (Method.on I f)).find? sig.reaches = _
  rw [find?_map_on keeps]
  unfold Sig.AnsweredBy at answered
  cases found : M.methods.find? sig.reaches with
  | none => rfl
  | some m =>
    rw [found] at answered
    have same : m.sig = sig := Option.some.inj answered
    subst same
    simp only [Option.map_some, Method.on]
    split <;> rfl

/-- A call through a signature an interface names reaches, in a module with
a policy around the methods the interface names, the method it reached
under the policy. -/
theorem find?_aroundOn (p : Policy ι) {I : Interface} {M : Module ι}
    (implemented : I.ImplementedBy M.methods) {sig : Sig} (named : sig ∈ I) :
    (M.aroundOn I p implemented).methods.find? sig.reaches =
      (M.methods.find? sig.reaches).map (·.around p) := by
  show (M.methods.map (Method.on I (·.around p))).find? sig.reaches = _
  rw [find?_map_on (f := (·.around p)) (fun _ => ⟨rfl, rfl⟩)]
  have answered := implemented.answered sig named
  unfold Sig.AnsweredBy at answered
  cases found : M.methods.find? sig.reaches with
  | none => rfl
  | some m =>
    rw [found] at answered
    have same : m.sig = sig := Option.some.inj answered
    subst same
    simp only [Option.map_some, Method.on_of_mem named]

/-- A call through a signature an interface does not name reaches, in a
module with a policy around the methods the interface names, the method
it reached. -/
theorem find?_aroundOn_other (p : Policy ι) {I : Interface} {M : Module ι}
    (implemented : I.ImplementedBy M.methods) {sig : Sig} (answered : sig.AnsweredBy M.methods)
    (other : sig ∉ I) :
    (M.aroundOn I p implemented).methods.find? sig.reaches = M.methods.find? sig.reaches := by
  show (M.methods.map (Method.on I (·.around p))).find? sig.reaches = _
  rw [find?_map_on (f := (·.around p)) (fun _ => ⟨rfl, rfl⟩)]
  unfold Sig.AnsweredBy at answered
  cases found : M.methods.find? sig.reaches with
  | none => rfl
  | some m =>
    rw [found] at answered
    have same : m.sig = sig := Option.some.inj answered
    subst same
    simp only [Option.map_some, Method.on_of_not_mem other]

private theorem find?_filter_of {p q : Method ι → Bool} :
    ∀ {l : List (Method ι)} {m : Method ι}, l.find? q = some m → p m = true →
      (l.filter p).find? q = some m
  | [], _, found, _ => by cases found
  | x :: l, m, found, kept => by
    rw [List.find?_cons] at found
    by_cases hit : q x = true
    · rw [hit] at found
      cases found
      simp [kept, hit]
    · rw [Bool.not_eq_true] at hit
      rw [hit] at found
      by_cases keep : p x = true <;> simp [keep, hit, find?_filter_of found kept]

/-- The methods selected out of a module by an interface it implements
implement it, each as it was. -/
theorem select_implements {I : Interface} {M : Module ι} (implemented : I.ImplementedBy M.methods) :
    I.ImplementedBy (M.select I implemented).methods :=
  .of_answered fun sig mem => by
    have answered := implemented.answered sig mem
    unfold Sig.AnsweredBy at answered ⊢
    cases found : M.methods.find? sig.reaches with
    | none => rw [found] at answered; cases answered
    | some m =>
      rw [found] at answered
      have same : m.sig = sig := Option.some.inj answered
      show ((M.methods.filter (·.sig ∈ I)).find? sig.reaches).map Method.sig = some sig
      rw [find?_filter_of found (by simp [same, mem])]
      exact congrArg some same

/-- No method rejected out of a module by an interface is named by it. -/
theorem reject_apart {I : Interface} {M : Module ι} (implemented : I.ImplementedBy M.methods) :
    ∀ m ∈ (M.reject I implemented).methods, m.sig ∉ I := by
  intro m mem
  simpa using (List.mem_filter.mp mem).2

end Module

namespace Contract

/-- A contract implements each interface it declares. -/
theorem implements (C : Contract) {I : Interface} (declared : I ∈ C.interfaces) :
    I.ImplementedBy C.methods :=
  C.conforms.implemented declared

end Contract
end Omegyu
