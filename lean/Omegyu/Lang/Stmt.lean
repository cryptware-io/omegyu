import Omegyu.Lang.CallGas
import Omegyu.Lang.Operand
import Omegyu.Lang.Packing

/-!
# Statements

The effects of a contract: reading and writing storage, emitting events,
reverting, branching, looping and calling other contracts.  A statement computes a value of a type
of the language, and statements are sequenced by `bind`, whose continuation
is a Lean function of the variable it binds.

Abstraction is Lean's: a reusable piece of contract logic is a Lean function
that returns a statement, and the compiler sees only what it returns.
-/

namespace Omegyu

/-- The arguments of an operation that takes one expression per type. -/
def Args (V : Ty → Type) : List Ty → Type
  | [] => Unit
  | τ :: τs => Expr V τ × Args V τs

/-- What storage holds at a place: a value of any type, a mapping from
keys, two structures side by side, a list of structures, or one of several
structures.  Shapes nest without limit: a mapping's value, a component, an
element and an alternative are shapes. -/
inductive Shape where
  /-- Reserved slots between fields of a record. A gap has no value to access. -/
  | gap (slots : Nat)
  | value (τ : Ty)
  | map (key : Ty) (rest : Shape)
  /-- The first structure, then the second. -/
  | prod (fst snd : Shape)
  /-- A count, and the structures at the indices below it. -/
  | list (elem : Shape)
  /-- A tag, the index of the alternative held, and a structure of each
  alternative's shape, each in its own place. -/
  | sum (alts : List Shape)
  deriving Repr, Inhabited

namespace Shape

mutual
/-- Whether two shapes are the same. -/
def beq : Shape → Shape → Bool
  | gap n, gap m => decide (n = m)
  | value τ, value σ => decide (τ = σ)
  | map κ a, map ι b => decide (κ = ι) && a.beq b
  | prod a b, prod c d => a.beq c && b.beq d
  | list a, list b => a.beq b
  | sum as, sum bs => beqs as bs
  | _, _ => false
/-- Whether two lists of shapes are the same. -/
def beqs : List Shape → List Shape → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && beqs as bs
  | _, _ => false
end

mutual
private theorem beq_refl : (a : Shape) → a.beq a = true
  | gap _ => by simp [beq]
  | value _ => by simp [beq]
  | map _ a => by simp [beq, beq_refl a]
  | prod a b => by simp [beq, beq_refl a, beq_refl b]
  | list a => by simp [beq, beq_refl a]
  | sum as => by simp [beq, beqs_refl as]
private theorem beqs_refl : (as : List Shape) → beqs as as = true
  | [] => by simp [beqs]
  | a :: as => by simp [beqs, beq_refl a, beqs_refl as]
end

mutual
private theorem eq_of_beq : (a b : Shape) → a.beq b = true → a = b
  | gap _, gap _, h => by simp [beq] at h; rw [h]
  | value _, value _, h => by simp [beq] at h; rw [h]
  | map _ a, map _ b, h => by
    simp only [beq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, eq_of_beq a b h.2]
  | prod a b, prod c d, h => by
    simp only [beq, Bool.and_eq_true] at h
    rw [eq_of_beq a c h.1, eq_of_beq b d h.2]
  | list a, list b, h => by
    simp only [beq] at h
    rw [eq_of_beq a b h]
  | sum as, sum bs, h => by
    simp only [beq] at h
    rw [eqs_of_beqs as bs h]
  | gap _, value _, h | gap _, map _ _, h | gap _, prod _ _, h | gap _, list _, h | gap _, sum _, h
  | value _, gap _, h | map _ _, gap _, h | prod _ _, gap _, h | list _, gap _, h | sum _, gap _, h
  | value _, map _ _, h | value _, prod _ _, h | value _, list _, h | value _, sum _, h
  | map _ _, value _, h | map _ _, prod _ _, h | map _ _, list _, h | map _ _, sum _, h
  | prod _ _, value _, h | prod _ _, map _ _, h | prod _ _, list _, h | prod _ _, sum _, h
  | list _, value _, h | list _, map _ _, h | list _, prod _ _, h | list _, sum _, h
  | sum _, value _, h | sum _, map _ _, h | sum _, prod _ _, h | sum _, list _, h => by
    simp [beq] at h
private theorem eqs_of_beqs : (as bs : List Shape) → beqs as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [beqs, Bool.and_eq_true] at h
    rw [eq_of_beq a b h.1, eqs_of_beqs as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [beqs] at h
end

instance : DecidableEq Shape := fun a b =>
  if h : a.beq b then isTrue (eq_of_beq a b h)
  else isFalse fun same => by subst same; exact h (beq_refl a)

/-- An alternative of a sum: the shape at an index of the list. -/
inductive Alt : List Shape → Shape → Type where
  | here {a : Shape} {as : List Shape} : Alt (a :: as) a
  | there {a b : Shape} {as : List Shape} : Alt as a → Alt (b :: as) a

/-- The index of an alternative. -/
def Alt.index : Alt alts a → Nat
  | .here => 0
  | .there m => m.index + 1

mutual
/-- The Lean type of what a structure of a shape holds: a function of the
keys for a mapping, a pair for a product, a list for a list, and for a sum
the alternative the tag selects, or nothing when no alternative has the
tag. -/
@[reducible] def denote : Shape → Type
  | gap _ => Unit
  | value τ => τ.denote
  | map κ rest => κ.denote → rest.denote
  | prod a b => a.denote × b.denote
  | list e => List e.denote
  | sum alts => Option (Alts alts)
/-- A value of one of some shapes, with its index: the Lean sum. -/
@[reducible] def Alts : List Shape → Type
  | [] => Empty
  | a :: as => a.denote ⊕ Alts as
end

/-- A value of an alternative as a value of one of the alternatives. -/
def Alt.inj : (m : Alt alts a) → a.denote → Alts alts
  | .here, x => .inl x
  | .there m, x => .inr (m.inj x)

end Shape

/-- A value of a type where a shape is expected. -/
instance : Coe Ty Shape := ⟨.value⟩

/-- Names and grouping for a storage shape. A product can represent a
pair, fields of one record or several nested records. A packed word
retains the same checked plan that its projections use. -/
inductive StorageInfo : Shape → Type where
  | raw {s} : StorageInfo s
  /-- A root with an explicit slot, carried through all its projections. -/
  | pinned {s} (base : Nat) : StorageInfo s → StorageInfo s
  | field {s} (name : String) : StorageInfo s → StorageInfo s
  | record {s} (name : String) : StorageInfo s → StorageInfo s
  | pair {a b} : StorageInfo a → StorageInfo b → StorageInfo (.prod a b)
  | mapping {k v} : StorageInfo v → StorageInfo (.map k v)
  | list {s} : StorageInfo s → StorageInfo (.list s)
  /-- A dynamic sequence whose count is logical and whose data words
  contain several elements each, starting at the low end. -/
  | packedList (element : Ty) (bits : Nat) : StorageInfo (.list (.value .u256))
  | alt {a rest} : StorageInfo a → StorageInfo (.sum rest) → StorageInfo (.sum (a :: rest))
  | packed (name : String) (plan : Std.Packing) (fields : List (String × Ty))
      (complete : fields.length = plan.fields.length) : StorageInfo (.value .u256)

/-- The way from a root of shape `top` to a place inside it.  Only a
mapping takes a key, only a product gives a component, only a list a count
or an element and only a sum a tag or an alternative, so a way that does
not fit the shapes cannot be written. -/
inductive Path (V : Ty → Type) (top : Shape) : Shape → Type where
  | here : Path V top top
  | key {κ : Ty} {rest : Shape} : Path V top (.map κ rest) → Expr V κ → Path V top rest
  | fst {a b : Shape} : Path V top (.prod a b) → Path V top a
  | snd {a b : Shape} : Path V top (.prod a b) → Path V top b
  | count {e : Shape} : Path V top (.list e) → Path V top (.value .u256)
  /-- The element at an index, whatever the count. -/
  | item {e : Shape} : Path V top (.list e) → Expr V .u256 → Path V top e
  | tag {alts : List Shape} : Path V top (.sum alts) → Path V top (.value .u256)
  /-- An alternative, whatever the tag. -/
  | alt {alts : List Shape} {a : Shape} : Path V top (.sum alts) → Shape.Alt alts a → Path V top a

/-- A place in storage: a root and the way from it.  A root is a name,
which is all that distinguishes it from the other roots; the compiler
chooses its slot. -/
structure Ref (V : Ty → Type) (shape : Shape) where
  region : Region
  name : String
  /-- The shape of the root. -/
  top : Shape
  path : Path V top shape
  info : StorageInfo top := .raw

namespace Ref

/-- A root of storage. -/
def root (name : String) (region : Region := .persistent) : Ref V shape :=
  ⟨region, name, shape, .here, .raw⟩

/-- The place a key maps to. -/
def get (r : Ref V (.map κ rest)) (key : Expr V κ) : Ref V rest :=
  ⟨r.region, r.name, r.top, .key r.path key, r.info⟩

/-- The first structure of a product. -/
def fst (r : Ref V (.prod a b)) : Ref V a := ⟨r.region, r.name, r.top, .fst r.path, r.info⟩

/-- The second structure of a product. -/
def snd (r : Ref V (.prod a b)) : Ref V b := ⟨r.region, r.name, r.top, .snd r.path, r.info⟩

/-- The count of a list. -/
def count (r : Ref V (.list e)) : Ref V (.value .u256) :=
  ⟨r.region, r.name, r.top, .count r.path, r.info⟩

/-- The element of a list at an index, whatever the count. -/
def item (r : Ref V (.list e)) (i : Expr V .u256) : Ref V e :=
  ⟨r.region, r.name, r.top, .item r.path i, r.info⟩

/-- The tag of a sum: the index of the alternative it holds. -/
def tag (r : Ref V (.sum alts)) : Ref V (.value .u256) :=
  ⟨r.region, r.name, r.top, .tag r.path, r.info⟩

/-- An alternative of a sum, whatever the tag. -/
def alt (r : Ref V (.sum alts)) (m : Shape.Alt alts a) : Ref V a :=
  ⟨r.region, r.name, r.top, .alt r.path m, r.info⟩

end Ref

/-- A root of storage as a value: what a part takes when the root it uses
is its user's choice.  A declared root is a place for every type of
variables; this is the one root they all name. -/
structure Root (shape : Shape) where
  name : String
  region : Region := .persistent
  info : StorageInfo shape := .raw

/-- The root's place, in code. -/
def Root.ref (r : Root shape) : Ref V shape :=
  ⟨r.region, r.name, shape, .here, r.info⟩

/-- The ether a call through a signature of some mutability may carry:
none, or an amount when the signature is payable.  A call through a view
or a method that takes no ether cannot be written with an amount. -/
inductive Ether (V : Ty → Type) (m : Mutability) : Type where
  | none : Ether V m
  | some (amount : Expr V .u256) (payable : m = .payable) : Ether V m

/-- The failure data is available only until the next call. Choose at
the call site whether to propagate it or just keep the status. -/
inductive CallStatus where
  | bubble
  | flag

def CallStatus.result : CallStatus → Ty
  | .bubble => .unit
  | .flag => .bool

/-- A statement over variables `V` that computes a value of type `τ`, in
a contract whose constructor installs a value of `ι`. Every statement of
one contract has the same `ι`, so reading the installed value needs no
type of its own and cannot disagree with the constructor. -/
inductive Stmt (V : Ty → Type) (ι : Operand) : Ty → Type where
  | ret {τ} : Expr V τ → Stmt V ι τ
  | bind {σ τ} : Stmt V ι σ → (V σ → Stmt V ι τ) → Stmt V ι τ
  | ite {τ} : Expr V .bool → Stmt V ι τ → Stmt V ι τ → Stmt V ι τ
  | load {τ} : Ref V (.value τ) → Stmt V ι τ
  | store {τ} : Ref V (.value τ) → Expr V τ → Stmt V ι .unit
  | revert {τ} : (e : ErrorDecl) → Args V e.params → Stmt V ι τ
  /-- Fails with Solidity's `Panic` of a code, as checked arithmetic does. -/
  | panic {τ} : (code : Nat) → Stmt V ι τ
  | emit : (e : EventDecl) → Args V e.params → Stmt V ι .unit
  /-- Runs the body for each index below a count, threading a value through
  the iterations. -/
  | loop {σ} : Expr V .u256 → Expr V σ → (V .u256 → V σ → Stmt V ι σ) → Stmt V ι σ
  /-- Calls a method of another account, with the ether it carries, and
  computes what it returns.  A call that fails fails this one with the same
  data. -/
  | call : Expr V .address → (sig : Sig) → Ether V sig.mutability → Args V sig.params → (gas : CallGas := .all) →
    Stmt V ι sig.result
  /-- Read-only call with raw calldata. Both outcomes carry exact bytes. -/
  | staticCall : Args V [.address, .bytes] → (gas : CallGas := .all) → Stmt V ι (.tuple [.bool, .bytes])
  /-- CALL with a target, wei amount and arbitrary input. Only the success
  flag escapes the call. -/
  | rawCall : Args V [.address, .u256, .bytes] → (gas : CallGas := .all) → Stmt V ι .bool
  /-- Run code at the target with this account's storage and message context. -/
  | delegateCall : Args V [.address, .bytes] → (gas : CallGas := .all) → Stmt V ι .bool
  /-- Init code and endowment. The result is zero on child failure. -/
  | create : Args V [.bytes, .u256] → Stmt V ι .address
  /-- Init code, salt and endowment. -/
  | create2 : Args V [.bytes, .u256, .u256] → Stmt V ι .address
  /-- CALL with no input or output area. -/
  | transfer : Expr V .address → Expr V .u256 → (gas : CallGas := .all) →
      (status : CallStatus := .bubble) → Stmt V ι status.result
  /-- Read the value the constructor installed from the current code image. -/
  | immutable : Stmt V ι ι.ty
  | calldata : Stmt V ι .bytes
  | hasCode : Expr V .address → Stmt V ι .bool
  /-- The ether an account holds. -/
  | balance : Expr V .address → Stmt V ι .u256

/-- The statement in a contract that installs another value, given where to
find its own: each read of the installed value becomes `read`, and the rest
is the same. Code written where `ι` is installed runs where `κ` is, as a
part of a contract that installs more, or behind a proxy that keeps the
value in storage. -/
def Stmt.given {V : Ty → Type} {ι κ : Operand} :
    {τ : Ty} → Stmt V ι τ → Stmt V κ ι.ty → Stmt V κ τ
  | _, .ret e, _ => .ret e
  | _, .bind x k, read => .bind (x.given read) fun v => (k v).given read
  | _, .ite b yes no, read => .ite b (yes.given read) (no.given read)
  | _, .load r, _ => .load r
  | _, .store r e, _ => .store r e
  | _, .revert e args, _ => .revert e args
  | _, .panic code, _ => .panic code
  | _, .emit e args, _ => .emit e args
  | _, .loop n seed body, read => .loop n seed fun i v => (body i v).given read
  | _, .call to sig ether args gas, _ => .call to sig ether args gas
  | _, .staticCall args gas, _ => .staticCall args gas
  | _, .rawCall args gas, _ => .rawCall args gas
  | _, .delegateCall args gas, _ => .delegateCall args gas
  | _, .create args, _ => .create args
  | _, .create2 args, _ => .create2 args
  | _, .transfer to amount gas status, _ => .transfer to amount gas status
  | _, .immutable, read => read
  | _, .calldata, _ => .calldata
  | _, .hasCode account, _ => .hasCode account
  | _, .balance account, _ => .balance account

end Omegyu
