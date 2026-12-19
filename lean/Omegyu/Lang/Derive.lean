import Omegyu.Lang.Policy

/-!
# Methods from methods

Functions from methods to methods that a contract applies to parts it did
not write: a change of the statement that sees the arguments
(`Method.rewrite`), one more parameter after the others (`Method.extend`),
another name, ether accepted, the method where another value is installed
(`Method.given`), and the change made only to the methods an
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

variable {ι κ : Operand}

namespace Fn

/-- The function with its statement changed by a function of its
arguments.  The change may move it to a contract that installs another
value. -/
def mapArgs {V : Ty → Type} {result result' : Ty} :
    {params : List Ty} → (Args V params → Stmt V ι result → Stmt V κ result') →
      Fn V ι params result → Fn V κ params result'
  | [], f, body => f () body
  | _ :: _, f, body => fun x => mapArgs (fun xs => f (.var x, xs)) (body x)

/-- The function with one more parameter after its own, which `f` sees with
the others when it changes the statement. -/
def extend {V : Ty → Type} {τ result result' : Ty} :
    {params : List Ty} → (Args V params → Expr V τ → Stmt V ι result → Stmt V ι result') →
      Fn V ι params result → Fn V ι (params ++ [τ]) result'
  | [], f, body => fun x => f () (.var x) body
  | _ :: _, f, body => fun y => extend (fun xs => f (.var y, xs)) (body y)

theorem All.mapArgs {result result' : Ty} {P : Stmt Ty.denote ι result → Prop}
    {Q : Stmt Ty.denote κ result' → Prop} :
    {params : List Ty} →
      {f : Args Ty.denote params → Stmt Ty.denote ι result → Stmt Ty.denote κ result'} →
        (∀ xs st, P st → Q (f xs st)) → {body : Fn Ty.denote ι params result} → All P body →
          All Q (Fn.mapArgs f body)
  | [], _, step, _, holds => step () _ holds
  | _ :: _, _, step, _, holds => fun x => All.mapArgs (fun xs => step (.var x, xs)) (holds x)

theorem All.extend {τ result result' : Ty} {P : Stmt Ty.denote ι result → Prop}
    {Q : Stmt Ty.denote ι result' → Prop} :
    {params : List Ty} →
      {f : Args Ty.denote params → Expr Ty.denote τ → Stmt Ty.denote ι result →
        Stmt Ty.denote ι result'} →
      (∀ xs x st, P st → Q (f xs x st)) → {body : Fn Ty.denote ι params result} → All P body →
        All Q (Fn.extend f body)
  | [], _, step, _, holds => fun _ => step () _ _ holds
  | _ :: _, _, step, _, holds => fun y => All.extend (fun xs => step (.var y, xs)) (holds y)

end Fn

/-! ## Methods from methods -/

namespace Method

/-- The method with its statement changed by a function of its arguments.
A view stays one, so the change must keep a read-only statement
read-only.  The change may move the method to a contract that installs
another value. -/
def rewrite (m : Method ι)
    (f : {V : Ty → Type} → Args V m.params → Stmt V ι m.result → Stmt V κ m.result)
    (quiet : m.mutability = .view → ∀ xs st, Stmt.ReadOnly st →
      Stmt.ReadOnly (f (V := Ty.denote) xs st)) : Method κ where
  name := m.name
  params := m.params
  result := m.result
  mutability := m.mutability
  body := Fn.mapArgs f m.body
  reads view := Fn.All.mapArgs (quiet view) (m.reads view)
  names := m.names
  claims := m.claims

/-- The method in a contract that installs another value, given where its
own is found: the same interface, each read of the installed value replaced
by `read`.  A view stays one, so `read` must write nothing. -/
def given (m : Method ι) (read : {V : Ty → Type} → Stmt V κ ι.ty)
    (quiet : Stmt.ReadOnly (read (V := Ty.denote))) : Method κ :=
  m.rewrite (fun _ st => st.given read) fun _ _ _ holds => holds.given quiet

/-- The method with one more parameter of type `τ` after its own, which `f`
sees with the others when it changes the statement.  A view stays one, so
the change must keep a read-only statement read-only. -/
def extend (m : Method ι) (τ : Ty)
    (f : {V : Ty → Type} → Args V m.params → Expr V τ → Stmt V ι m.result → Stmt V ι m.result)
    (quiet : m.mutability = .view → ∀ xs x st, Stmt.ReadOnly st →
      Stmt.ReadOnly (f (V := Ty.denote) xs x st)) : Method ι where
  name := m.name
  params := m.params ++ [τ]
  result := m.result
  mutability := m.mutability
  body := Fn.extend f m.body
  reads view := Fn.All.extend (quiet view) (m.reads view)
  names := m.names
  claims := m.claims

/-- The method under another name, which changes its selector. -/
def rename (name : String) (m : Method ι) : Method ι := { m with name }

/-- The method, taking ether.  A caller that sends none sees the method it
was; a view cannot be made payable, since a call through its signature is
static. -/
def makePayable (m : Method ι)
    (_writes : m.mutability ≠ .view := by
      derived first
        | decide
        | refuse "A view takes no ether, because a call through its signature is static. \
            Make a method that changes state payable.") : Method ι :=
  { m with mutability := .payable, reads := fun payable => nomatch payable }

/-- The change made to a method when an interface names its signature;
other methods are left as they are. -/
def on (I : Interface) (f : Method ι → Method ι) (m : Method ι) : Method ι :=
  if m.sig ∈ I then f m else m

/-- The change made to a method when an interface does not name its
signature. -/
def off (I : Interface) (f : Method ι → Method ι) (m : Method ι) : Method ι :=
  if m.sig ∈ I then m else f m

/-- The change made to a method that may write, which may rely on that;
views are left as they are. -/
def onWriting (f : (m : Method ι) → m.mutability ≠ .view → Method ι) (m : Method ι) :
    Method ι :=
  if view : m.mutability = .view then m else f m view

end Method

/-- The receiver in a contract that installs another value, given where its
own is found. -/
def Receiver.given (r : Receiver ι) (read : {V : Ty → Type} → Stmt V κ ι.ty) : Receiver κ :=
  ⟨r.body.given read, r.claims⟩

namespace Module

/-- The module in a contract that installs another value, given where its
own is found: every method keeps its signature, so the module implements
the interfaces it was built for.  A part that reads its own value is put
this way into a contract that installs more than that value. -/
def given (M : Module ι) (read : {V : Ty → Type} → Stmt V κ ι.ty)
    (quiet : Stmt.ReadOnly (read (V := Ty.denote))) : Module κ :=
  { methods := M.methods.map (·.given read quiet), interfaces := M.interfaces }

/-- The change made to the methods of the module that an interface names,
which the module must implement; the others are left as they are. -/
def mapOn (I : Interface) (f : Method ι → Method ι) (M : Module ι)
    (_implemented : I.ImplementedBy M.methods := by implements_proof) : Module ι :=
  M.mapMethods (Method.on I f)

/-- The change made to the methods of the module that an interface, which
the module implements, does not name. -/
def mapOff (I : Interface) (f : Method ι → Method ι) (M : Module ι)
    (_implemented : I.ImplementedBy M.methods := by implements_proof) : Module ι :=
  M.mapMethods (Method.off I f)

/-- The methods of the module that an interface names, which the module
must implement; they implement it. -/
def select (I : Interface) (M : Module ι)
    (_implemented : I.ImplementedBy M.methods := by implements_proof) : Module ι :=
  { methods := M.methods.filter (·.sig ∈ I), interfaces := [I] }

/-- The methods of the module that an interface, which the module
implements, does not name. -/
def reject (I : Interface) (M : Module ι)
    (_implemented : I.ImplementedBy M.methods := by implements_proof) : Module ι :=
  { methods := M.methods.filter (·.sig ∉ I) }

/-- The module with a policy around the methods an interface names, which
the module must implement; each keeps its signature. -/
def aroundOn (I : Interface) (p : Policy ι) (M : Module ι)
    (_implemented : I.ImplementedBy M.methods := by implements_proof) : Module ι :=
  { methods := M.methods.map (Method.on I (·.around p)), interfaces := M.interfaces }

end Module
end Omegyu
