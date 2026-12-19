import Omegyu.Dsl.Parts
import Omegyu.Logic.Encoding
import Omegyu.Logic.Given

/-!
# Contracts of several parts

A part's methods are written for the value its own constructor returns.
In a contract of several parts they read that value where the contract
holds it.  `Method.call_reading` says that nothing else changes: the method
answers a call as it did where its own value was all that was installed.
`Method.call_unread` is the case of a part that installs nothing, beside
one that does.

`Part.setup_append` says what the constructor of two parts is: the code of
the first on its arguments, then the code of the second on its own, joined.
`Part.run_join_pair` says what joining does when both install a value: the
second runs from the state the first left, and the result is both values.
`run_join_right`, `run_join_left` and `run_join_none` are the cases where a
part installs nothing.  `Fn.run_invoke` is how `Part.on` passes arguments.

`Part.setup_on` and `Part.run_on` say what a part does with its arguments
taken from others.  `Contract.run_part` says that a contract's part is set
up as the contract is constructed.

Changes to `Omegyu/Dsl/Parts.lean` that these proofs reject.  Each was
checked on 2026-12-19 in a copy of the module, beside an unchanged copy
that passed:

| Change | Rejected by |
|---|---|
| Two values: the second constructor runs first | `Part.run_join_pair` |
| Nothing, then a value: the first constructor is dropped | `Part.run_join_right` |
| A value, then nothing: the second constructor runs first | `Part.run_join_left` |
| Nothing twice: the second constructor is dropped | `Part.run_join_none` |
| `Part.append` puts the second part's methods first | `Part.methods_append` |
| `Part.append` puts the second part's cells first | `Part.cells_append` |
| `Part.on` runs the part's constructor twice | `Part.setup_on` |
| `Part.on` drops the part's cells | `Part.module_on` |
| `Fn.operands` runs the function's code twice | `Fn.apply_operands` |
| `Contract.part` runs the constructor twice | `Contract.run_part` |
| `Contract.part` drops the contract's methods | `Contract.part_module` |

A copy of `Fn.invoke` that runs the function's code twice fails the proof
of `Fn.run_invoke`.  `Part.run_on` rests on `Part.setup_on` and
`Fn.run_invoke`.  `Method.call_reading` and `Method.call_unread` rest on
`Stmt.run_given`, whose rejected changes are listed in
`Omegyu/Logic/Given.lean`.  A wrong function of two parameter lists is
rejected where it is defined: each `Part.Chain` instance proves `apply`
for its own.
-/

namespace Omegyu

variable {ι κ : Operand}

/-- A method that reads its value within a larger installed one answers a
call as it did where its own value was all that was installed.  That value
is what the field finds in what the contract installed.  It has a fixed
width, so it is the value of the words that hold it. -/
theorem Method.call_reading (m : Method ι) (uniform : m.Uniform) (field : κ.Field ι)
    (fixed : ι.ty.dynamic = false) (args : Values m.params) (c : Context) (value : ι.ty.denote)
    (found : (field.wire (.var (κ.ty.decode c.immutables))).eval c = .ok value) (s : State) :
    (m.reading field).call args c s = m.call args (c.withInstalled (ι.ty.encode value)) s := by
  refine Method.call_given_installed m uniform field.read field.read_readOnly args c _ ?_ s
  intro _ _ s
  simp only [Operand.Field.read, Stmt.indexed, Stmt.run,
    Ty.decode_encode _ _ (Ty.fits_of_static _ _ fixed)]
  show (do
      let found ← (field.wire (.var (κ.ty.decode c.immutables))).eval c
      pure (found, s)) = _
  rw [found]
  rfl

/-- A method of a part that installs nothing answers a call the same way
beside a part that installs a value. -/
theorem Method.call_unread {E : (Ty → Type) → Type}
    {valid : Expr.Alias (fun V => Expr V (.tuple [] [])) E} {host : Type}
    {value : Value host (.tuple [] [])} (m : Method ⟨.tuple [] [], E, valid, host, value⟩)
    (uniform : m.Uniform) (args : Values m.params) (c : Context) (s : State) :
    (m.given (κ := κ) (.ret (.const ())) (.ret _)).call args c s =
      m.call args (c.withInstalled []) s :=
  Method.call_given_installed m uniform (.ret (.const ())) (.ret _) args c [] (fun _ _ _ => rfl) s

namespace Part

variable {as bs out : List Operand} {μ : Operand}

/-- The constructor of two parts side by side is the code of both, in
order: the first's on its arguments, then the second's on its own. -/
theorem setup_append {both : Operand} [side : Operand.Beside ι κ both]
    [params : Chain as bs out] (a : Part as ι) (b : Part bs κ)
    (xs : Values (as.map Operand.ty)) (ys : Values (bs.map Operand.ty)) :
    Fn.apply ((a ++ b).setup (κ := μ)) (params.args xs ys) =
      side.join (Fn.apply a.setup xs) (Fn.apply b.setup ys) := by
  show Fn.apply (params.chain a.setup fun first => Fn.map (side.join first) b.setup)
    (params.args xs ys) = _
  rw [params.apply, Fn.apply_map]

/-- Two parts that each install a value: the constructor returns both, the
first's state passing to the second. -/
theorem run_join_pair (first : Stmt Ty.denote μ ι.ty) (second : Stmt Ty.denote μ κ.ty)
    (c : Context) (s : State) :
    (Operand.Beside.join (ι := ι) (κ := κ) first second).indexed.run c s = (do
      let (x, s₁) ← first.indexed.run c s
      let (y, s₂) ← second.indexed.run c s₁
      pure ((x, y, ()), s₂)) := by
  delta Operand.Beside.pair
  simp only [Stmt.indexed, Stmt.run]
  cases first.indexed.run c s with
  | error e => rfl
  | ok r =>
    obtain ⟨x, s₁⟩ := r
    show (second.indexed.run c s₁ >>= _) = (second.indexed.run c s₁ >>= _)
    cases second.indexed.run c s₁ <;> rfl

section Nothing

variable {E : (Ty → Type) → Type} {valid : Expr.Alias (fun V => Expr V (.tuple [] [])) E}
  {host : Type} {value : Value host (.tuple [] [])}

/-- A part that installs nothing before one that installs a value: its
constructor runs first, and the value is the second's. -/
theorem run_join_right (first : Stmt Ty.denote μ (.tuple [] [])) (second : Stmt Ty.denote μ κ.ty)
    (c : Context) (s : State) :
    ((Operand.Beside.right (κ := κ) (E := E) (valid := valid) (host := host)
      (value := value)).join first second).indexed.run c s = (do
      let (_, s₁) ← first.indexed.run c s
      second.indexed.run c s₁) := by
  delta Operand.Beside.right
  simp only [Stmt.indexed, Stmt.run]

/-- A part that installs nothing after one that installs a value: its
constructor runs second, and the value is the first's. -/
theorem run_join_left (first : Stmt Ty.denote μ ι.ty) (second : Stmt Ty.denote μ (.tuple [] []))
    (c : Context) (s : State) :
    ((Operand.Beside.left (ι := ι) (E := E) (valid := valid) (host := host)
      (value := value)).join first second).indexed.run c s = (do
      let (x, s₁) ← first.indexed.run c s
      let (_, s₂) ← second.indexed.run c s₁
      pure (x, s₂)) := by
  delta Operand.Beside.left
  simp only [Stmt.indexed, Stmt.run]
  cases first.indexed.run c s with
  | error e => rfl
  | ok r =>
    obtain ⟨x, s₁⟩ := r
    show (second.indexed.run c s₁ >>= _) = (second.indexed.run c s₁ >>= _)
    cases second.indexed.run c s₁ <;> rfl

/-- Two parts that install nothing: their constructors run in order. -/
theorem run_join_none (first second : Stmt Ty.denote μ (.tuple [] [])) (c : Context)
    (s : State) :
    ((Operand.Beside.none (E := E) (valid := valid) (host := host)
      (value := value)).join first second).indexed.run c s = (do
      let (_, s₁) ← first.indexed.run c s
      second.indexed.run c s₁) := by
  delta Operand.Beside.none
  simp only [Stmt.indexed, Stmt.run]

end Nothing

/-- The methods of two parts side by side are the first's, then the
second's, each reading its own value. -/
theorem methods_append {both : Operand} [side : Operand.Beside ι κ both]
    [Chain as bs out] (a : Part as ι) (b : Part bs κ) :
    (a ++ b).module.methods = (side.first a.module).methods ++ (side.second b.module).methods :=
  rfl

end Part

/-- A function at some expressions evaluates each once, in order, and then
is its statement at their values.  `Part.on` gives a constructor its
arguments this way. -/
theorem Fn.run_invoke {result : Ty} :
    {params : List Ty} → (f : Fn Ty.denote ι params result) → (xs : Args Ty.denote params) →
    (c : Context) → (s : State) →
      (Fn.invoke f xs).indexed.run c s = (do
        let vs ← xs.values c
        (Fn.apply f vs).indexed.run c s)
  | [], _, _, _, _ => rfl
  | _ :: _, f, (x, xs), c, s => by
    show (Stmt.bind (.ret x) fun v => (Fn.invoke (f v) xs).indexed).run c s = _
    simp only [Stmt.run, Args.values]
    cases x.eval c with
    | error e => rfl
    | ok v =>
      show (Fn.invoke (f v) xs).indexed.run c s = _
      rw [Fn.run_invoke (f v) xs c s]
      cases xs.values c <;> rfl

namespace Part

variable {μ : Operand} {ps qs : List Operand} {T F : (Ty → Type) → Type}

/-- A part with its arguments taken from others is its own constructor at
what `route` gives of the new arguments. -/
theorem setup_on (p : Part ps ι) [inputs : Operand.Inputs ps T] [arrows : Operand.Arrows qs T F]
    (route : {V : Ty → Type} → F V) (xs : Values (qs.map Operand.ty)) :
    Fn.apply ((p.on qs route).setup (κ := μ)) xs =
      Fn.invoke (p.setup (κ := μ)) (inputs.args (arrows.result route (Values.vars xs))) :=
  arrows.apply_fn _ route xs

/-- It evaluates each of those arguments once, in order, and then runs the
part's constructor at their values. -/
theorem run_on (p : Part ps ι) [inputs : Operand.Inputs ps T] [arrows : Operand.Arrows qs T F]
    (route : {V : Ty → Type} → F V) (xs : Values (qs.map Operand.ty)) (c : Context)
    (s : State) :
    (Fn.apply ((p.on qs route).setup (κ := μ)) xs).indexed.run c s = (do
      let vs ← (inputs.args (arrows.result route (Values.vars xs))).values c
      (Fn.apply (p.setup (κ := μ)) vs).indexed.run c s) := by
  rw [setup_on, Fn.run_invoke]

/-- Arguments from others change neither the methods, the cells nor the
reserved storage. -/
theorem module_on (p : Part ps ι) [Operand.Inputs ps T] [Operand.Arrows qs T F]
    (route : {V : Ty → Type} → F V) :
    (p.on qs route).module = p.module ∧ (p.on qs route).cells = p.cells ∧
      (p.on qs route).claims = p.claims :=
  ⟨rfl, rfl, rfl⟩

/-- Parts side by side are set up at the cells of both and reserve the
storage of both. -/
theorem cells_append {both : Operand} [Operand.Beside ι κ both] [Chain as bs out]
    (a : Part as ι) (b : Part bs κ) :
    (a ++ b).cells = a.cells ++ b.cells ∧ (a ++ b).claims = a.claims ++ b.claims :=
  ⟨rfl, rfl⟩

end Part

theorem Fn.apply_operands {ρ : Ty} :
    {ts : List Ty} → (body : Fn Ty.denote ι ts ρ) →
    (xs : Values ((ts.map Operand.of).map Operand.ty)) →
      Fn.apply (Fn.operands body) xs = Fn.apply body (Values.wire xs)
  | [], _, _ => rfl
  | _ :: _, body, (x, xs) => apply_operands (body x) xs

namespace Contract

/-- A contract's part is set up as the contract is constructed, wherever
it runs: the constructor reads no installed value. -/
theorem run_part (C : Contract) {μ : Operand}
    (xs : Values ((C.ctorParams.map Operand.of).map Operand.ty)) (c : Context) (s : State) :
    (Fn.apply (C.part.setup (κ := μ)) xs).indexed.run c s =
      (Fn.apply C.ctor (Values.wire xs)).indexed.run c s := by
  obtain ⟨_, rel⟩ := Fn.Related.apply (Values.wire xs) (C.uniform.ctor Ty.denote Blank)
  show (Fn.apply (Fn.operands (Fn.map _ C.ctor)) xs).indexed.run c s = _
  rw [Fn.apply_operands, Fn.apply_map]
  exact Stmt.run_given rel _ c c.immutables (fun _ _ _ => rfl) s

/-- It has the contract's methods and interfaces. It names no cell and
reserves no storage of its own: the methods carry the contract's claims. -/
theorem part_module (C : Contract) :
    C.part.module.methods = C.methods ∧ C.part.module.interfaces = C.interfaces ∧
      C.part.cells = [] ∧ C.part.claims = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

end Contract

end Omegyu
