import Omegyu.Lang.Policy

/-!
# Methods from methods

Functions from methods to methods that a contract applies to parts it did
not write: a change of the statement that sees the arguments
(`Method.rewrite`), one more parameter after the others (`Method.extend`),
another name, ether accepted, and the change made only to the methods an
interface names, which the module must implement.  A policy is the change
blind to the arguments.  A change that keeps every method's signature keeps
the interfaces a module was built to implement; any other drops them.
Methods built from signatures are in `Omegyu/Dsl/Interface.lean`; the laws
are in `Omegyu/Logic/Derive.lean`.
-/

namespace Omegyu

/-! ## Arguments as expressions -/

namespace Values

/-- Values as expressions of the variables that hold them: what a method's
code sees of its arguments when it runs. -/
def vars : {τs : List Ty} → Values τs → Args Ty.denote τs
  | [], _ => ()
  | _ :: _, (x, xs) => (.var x, vars xs)

/-- Values with one more after the last. -/
def snoc {τ : Ty} : {τs : List Ty} → Values τs → τ.denote → Values (τs ++ [τ])
  | [], _, y => (y, ())
  | _ :: _, (x, xs), y => (x, snoc xs y)

end Values

namespace Fn

/-- The function with its statement changed by a function of its
arguments. -/
def mapArgs {V : Ty → Type} {result result' : Ty} :
    {params : List Ty} → (Args V params → Stmt V result → Stmt V result') →
      Fn V params result → Fn V params result'
  | [], f, body => f () body
  | _ :: _, f, body => fun x => mapArgs (fun xs => f (.var x, xs)) (body x)

/-- The function with one more parameter after its own, which `f` sees with
the others when it changes the statement. -/
def extend {V : Ty → Type} {τ result result' : Ty} :
    {params : List Ty} → (Args V params → Expr V τ → Stmt V result → Stmt V result') →
      Fn V params result → Fn V (params ++ [τ]) result'
  | [], f, body => fun x => f () (.var x) body
  | _ :: _, f, body => fun y => extend (fun xs => f (.var y, xs)) (body y)

theorem All.mapArgs {result result' : Ty} {P : Stmt Ty.denote result → Prop}
    {Q : Stmt Ty.denote result' → Prop} :
    {params : List Ty} →
      {f : Args Ty.denote params → Stmt Ty.denote result → Stmt Ty.denote result'} →
        (∀ xs st, P st → Q (f xs st)) → {body : Fn Ty.denote params result} → All P body →
          All Q (Fn.mapArgs f body)
  | [], _, step, _, holds => step () _ holds
  | _ :: _, _, step, _, holds => fun x => All.mapArgs (fun xs => step (.var x, xs)) (holds x)

theorem All.extend {τ result result' : Ty} {P : Stmt Ty.denote result → Prop}
    {Q : Stmt Ty.denote result' → Prop} :
    {params : List Ty} →
      {f : Args Ty.denote params → Expr Ty.denote τ → Stmt Ty.denote result →
        Stmt Ty.denote result'} →
      (∀ xs x st, P st → Q (f xs x st)) → {body : Fn Ty.denote params result} → All P body →
        All Q (Fn.extend f body)
  | [], _, step, _, holds => fun _ => step () _ _ holds
  | _ :: _, _, step, _, holds => fun y => All.extend (fun xs => step (.var y, xs)) (holds y)

end Fn

/-! ## Methods from methods -/

namespace Method

/-- The method with its statement changed by a function of its arguments.
A view stays one, so the change must keep a read-only statement
read-only. -/
def rewrite (m : Method)
    (f : {V : Ty → Type} → Args V m.params → Stmt V m.result → Stmt V m.result)
    (quiet : m.mutability = .view → ∀ xs st, Stmt.ReadOnly st →
      Stmt.ReadOnly (f (V := Ty.denote) xs st)) : Method where
  name := m.name
  params := m.params
  result := m.result
  mutability := m.mutability
  body := Fn.mapArgs f m.body
  reads view := Fn.All.mapArgs (quiet view) (m.reads view)
  names := m.names
  claims := m.claims

/-- The method with one more parameter of type `τ` after its own, which `f`
sees with the others when it changes the statement.  A view stays one, so
the change must keep a read-only statement read-only. -/
def extend (m : Method) (τ : Ty)
    (f : {V : Ty → Type} → Args V m.params → Expr V τ → Stmt V m.result → Stmt V m.result)
    (quiet : m.mutability = .view → ∀ xs x st, Stmt.ReadOnly st →
      Stmt.ReadOnly (f (V := Ty.denote) xs x st)) : Method where
  name := m.name
  params := m.params ++ [τ]
  result := m.result
  mutability := m.mutability
  body := Fn.extend f m.body
  reads view := Fn.All.extend (quiet view) (m.reads view)
  names := m.names
  claims := m.claims

/-- The method under another name, which changes its selector. -/
def rename (name : String) (m : Method) : Method := { m with name }

/-- The method, taking ether.  A caller that sends none sees the method it
was; a view cannot be made payable, since a call through its signature is
static. -/
def makePayable (m : Method) (_writes : m.mutability ≠ .view := by decide) : Method :=
  { m with mutability := .payable, reads := fun payable => nomatch payable }

/-- The change made to a method when an interface names its signature;
other methods are left as they are. -/
def on (I : Interface) (f : Method → Method) (m : Method) : Method := if m.sig ∈ I then f m else m

/-- The change made to a method when an interface does not name its
signature. -/
def off (I : Interface) (f : Method → Method) (m : Method) : Method :=
  if m.sig ∈ I then m else f m

/-- The change made to a method that may write, which may rely on that;
views are left as they are. -/
def onWriting (f : (m : Method) → m.mutability ≠ .view → Method) (m : Method) : Method :=
  if view : m.mutability = .view then m else f m view

end Method

namespace Module

/-- The change made to the methods of the module that an interface names,
which the module must implement; the others are left as they are. -/
def mapOn (I : Interface) (f : Method → Method) (M : Module)
    (_implemented : I.ImplementedBy M.methods := by implements_proof) : Module :=
  M.mapMethods (Method.on I f)

/-- The change made to the methods of the module that an interface, which
the module implements, does not name. -/
def mapOff (I : Interface) (f : Method → Method) (M : Module)
    (_implemented : I.ImplementedBy M.methods := by implements_proof) : Module :=
  M.mapMethods (Method.off I f)

/-- The methods of the module that an interface names, which the module
must implement; they implement it. -/
def select (I : Interface) (M : Module)
    (_implemented : I.ImplementedBy M.methods := by implements_proof) : Module :=
  { methods := M.methods.filter (·.sig ∈ I), interfaces := [I] }

/-- The methods of the module that an interface, which the module
implements, does not name. -/
def reject (I : Interface) (M : Module)
    (_implemented : I.ImplementedBy M.methods := by implements_proof) : Module :=
  { methods := M.methods.filter (·.sig ∉ I) }

/-- The module with a policy around the methods an interface names, which
the module must implement; each keeps its signature. -/
def aroundOn (I : Interface) (p : Policy) (M : Module)
    (_implemented : I.ImplementedBy M.methods := by implements_proof) : Module :=
  { methods := M.methods.map (Method.on I (·.around p)), interfaces := M.interfaces }

end Module
end Omegyu
