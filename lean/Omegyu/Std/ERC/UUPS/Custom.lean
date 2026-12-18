import Omegyu.Std.ERC.UUPS

/-! # UUPS with a custom authorization hook

The caller supplies a check on the proposed implementation, a typed
initialization plan and any additional methods. The application owns
the authorization policy and the state it consults. The proxy slot and
the version are reserved against arbitrary application writes.
-/

namespace Omegyu.Std.UUPS

open Dsl

def launch {V} (body : Stmt V .unit) : Code V Unit := do
  onlyProxy
  Code.block (Initializable.start body)

def setup {ts} (plan : Initializable.Plan ts) : plan.sig.Handler :=
  Handler.ofArgs fun args => launch (Initializable.run args plan.parts).toUnit

inductive Custom (check : Action [Address] Unit) (root : FieldDecl) : Permission where
  | first (body : Stmt Ty.denote .unit) :
    Stmt.Private root body → Custom check root (launch body).toUnit
  | change (a : Expr Ty.denote .address) (data : Expr Ty.denote .bytes) :
    Stmt.Private root (check a).toUnit → Custom check root (upgrade check a data).toUnit
  | later (m : Initializable.Migration) (auth : Authority) (body : Stmt Ty.denote .unit) :
    Stmt.Private root (auth.check (V := Ty.denote)).toUnit → Stmt.Private root body →
    Custom check root (Initializable.migrate m auth body).toUnit

def customClaim (check : Action [Address] Unit) (root : FieldDecl) : Reservation :=
  { root, entry := Stmt.Protected root (Custom check root) }

def customModule {ts} (check : Action [Address] Unit) (plan : Initializable.Plan ts) : Module :=
  let claims := [customClaim check ERC1967Proxy.Slots.Roots.implementation.decl,
    customClaim check Initializable.version.decl] ++ plan.reservations
  { methods := [{ plan.sig.implement (setup plan) with claims }]
    interfaces := [[plan.sig]] } ++ upgrades check ++ plan.api

def custom (name : String) {ts : List Ty} (authorizeUpgrade : Action [Address] Unit)
    (plan : Initializable.Plan ts) (app : Module := ∅)
    (layout : Layout.For (gathered Stmt.touched (Sig.Out.fn .address identify)
        (entered (customModule authorizeUpgrade plan ++ app).methods none))
      (gathered Stmt.pins (Sig.Out.fn .address identify)
        (entered (customModule authorizeUpgrade plan ++ app).methods none)) :=
      by exact Omegyu.Layout.For.proxy)
    (conforms : Interface.Conform (customModule authorizeUpgrade plan ++ app).interfaces
        (customModule authorizeUpgrade plan ++ app).methods :=
      by implements_proof)
    (bound : BoundResults (Sig.Out.fn .address identify)
        (customModule authorizeUpgrade plan ++ app).methods none :=
      by decide +kernel)
    (uniform : UniformBodies (Sig.Out.fn .address identify)
        (customModule authorizeUpgrade plan ++ app).methods none :=
      by uniform_proof)
    (ownership : Ownership (Sig.Out.fn .address identify)
        (entered (customModule authorizeUpgrade plan ++ app).methods none) :=
      by ownership_proof) : Contract :=
  (customModule authorizeUpgrade plan ++ app).deployed name identify
    (layout := layout)
    (conforms := conforms) (bound := bound) (uniform := uniform) (ownership := ownership)

end Omegyu.Std.UUPS
