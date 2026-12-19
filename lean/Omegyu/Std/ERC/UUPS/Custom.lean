import Omegyu.Std.ERC.UUPS

/-! # UUPS with a custom authorization hook

The caller supplies a check on the proposed implementation, the part to
set up behind the proxy and any additional methods. The application owns
the authorization policy and the state it consults. The proxy slot and
the version are reserved against arbitrary application writes.

The part is the one a direct deployment takes, such as
`ERC20.issued ++ Ownable.twoStep`. Its constructor becomes `initialize`,
which runs once and only through a proxy, and its arguments are those of
that method.
-/

namespace Omegyu.Std.UUPS

open Dsl

variable {params : List Operand}

def launch {V} (body : Stmt V Self .unit) : Code V Self Unit := do
  onlyProxy
  Code.block (Initializable.start body)

/-- The code of `initialize`: the part's constructor, once and through a
proxy. -/
def setup (p : Part params .unit) {V : Ty → Type} : Fn V Self (params.map Operand.ty) .unit :=
  Fn.map (fun body => (launch body).toUnit) p.setup

inductive Custom (check : Action [Address] Unit) (root : FieldDecl) : Permission where
  | first (body : Stmt Ty.denote Self .unit) :
    Stmt.Private root body → Custom check root (launch body).toUnit
  | change (a : Expr Ty.denote .address) (data : Expr Ty.denote .bytes) :
    Stmt.Private root (check (ι := Self) a).toUnit →
    Custom check root (upgrade check a data).toUnit
  | later {ι : Operand} (m : Initializable.Migration) (auth : Authority)
      (body : Stmt Ty.denote ι .unit) :
    Stmt.Private root (auth.check (ι := ι) (V := Ty.denote)).toUnit → Stmt.Private root body →
    Custom check root (Initializable.migrate m auth body).toUnit

def customClaim (check : Action [Address] Unit) (root : FieldDecl) : Reservation :=
  { root, entry := Stmt.Protected root (Custom check root) }

/-- The `initialize` method of a part behind a UUPS proxy. It reserves the
proxy slot and the version, and carries what the part reserves. -/
def entry (check : Action [Address] Unit) (p : Part params .unit) : Method Self where
  name := "initialize"
  params := params.map Operand.ty
  body := setup p
  claims := customClaim check ERC1967Proxy.Slots.Roots.implementation.decl ::
    customClaim check Initializable.version.decl :: p.claims

/-- The methods of an implementation: `initialize`, the upgrade interface
and those of the part, which read nothing the implementation installs. -/
def customModule (check : Action [Address] Unit) (p : Part params .unit) : Module Self :=
  { methods := [entry check p], interfaces := [[Initializable.sig params]] } ++ upgrades check ++
    p.module.given (.ret (.const ())) (.ret _)

/-- A part behind a UUPS proxy as the part its implementation deploys: the
constructor records the implementation's address, and the part's own
constructor is `initialize`. The cells are the part's. -/
def hosted (check : Action [Address] Unit) (p : Part params .unit) (app : Module Self := ∅) :
    Part [] Self :=
  { (customModule check p ++ app).behind identify with cells := p.cells }

/-- The implementation of a part behind UUPS proxies. `authorizeUpgrade`
checks a proposed implementation, and `app` adds methods that read the
implementation's own address, such as migrations. -/
def custom (name : String) (authorizeUpgrade : Action [Address] Unit)
    {ι : Operand} {params : List Operand} (p : Part params ι) (app : Module Self := ∅)
    (stored : ι = .unit := by stored_proof)
    (distinct : (hosted authorizeUpgrade (p.plain stored) app).cells.Pairwise
        Part.Cell.Distinct := by distinct_proof)
    (layout : Layout.For
        (gathered Stmt.touched ((hosted authorizeUpgrade (p.plain stored) app).setup (κ := .unit))
          (entered (hosted authorizeUpgrade (p.plain stored) app).module.methods none))
        (gathered Stmt.pins ((hosted authorizeUpgrade (p.plain stored) app).setup (κ := .unit))
          (entered (hosted authorizeUpgrade (p.plain stored) app).module.methods none)) :=
      by derived exact Omegyu.Layout.For.proxy)
    (conforms : Interface.Conform (hosted authorizeUpgrade (p.plain stored) app).module.interfaces
        (hosted authorizeUpgrade (p.plain stored) app).module.methods :=
      by implements_proof)
    (uniform : UniformBodies ((hosted authorizeUpgrade (p.plain stored) app).setup (κ := .unit))
        (hosted authorizeUpgrade (p.plain stored) app).module.methods none :=
      by uniform_proof)
    (ownership : Ownership ((hosted authorizeUpgrade (p.plain stored) app).setup (κ := .unit))
        (entered (hosted authorizeUpgrade (p.plain stored) app).module.methods none) :=
      by ownership_proof) : Contract :=
  (hosted authorizeUpgrade (p.plain stored) app).deployed name
    (distinct := distinct) (layout := layout)
    (conforms := conforms) (uniform := uniform) (ownership := ownership)

end Omegyu.Std.UUPS
