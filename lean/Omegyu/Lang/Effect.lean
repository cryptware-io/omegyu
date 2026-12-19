import Omegyu.Lang.Semantics

/-!
# What a statement may do to the state

A statement is read-only when no path through it writes storage, emits an
event, sends ether or calls a method of another account that is not a
view.  The property follows the statement's structure and asks it of every
value a binder may receive, so it is proved by applying its constructors and
it yields a law about running: `Stmt.ReadOnly.state` in
`Omegyu/Logic/Effect.lean`.
-/

namespace Omegyu

namespace Stmt

/-- A statement that writes no storage and emits no event. -/
inductive ReadOnly {ι : Operand} : {τ : Ty} → Stmt Ty.denote ι τ → Prop where
  | ret {τ} (e : Expr Ty.denote τ) : ReadOnly (.ret e)
  | bind {σ τ} {x : Stmt Ty.denote ι σ} {k : σ.denote → Stmt Ty.denote ι τ} :
    ReadOnly x → (∀ v, ReadOnly (k v)) → ReadOnly (.bind x k)
  | ite {τ} {b : Expr Ty.denote .bool} {t e : Stmt Ty.denote ι τ} :
    ReadOnly t → ReadOnly e → ReadOnly (.ite b t e)
  | load {τ} (r : Ref Ty.denote (.value τ)) : ReadOnly (.load r)
  | revert {τ} (e : ErrorDecl) (xs : Args Ty.denote e.params) : ReadOnly (.revert (τ := τ) e xs)
  | panic {τ} (code : Nat) : ReadOnly (.panic (τ := τ) code)
  | loop {σ} {n : Expr Ty.denote .u256} {init : Expr Ty.denote σ}
    {body : U256 → σ.denote → Stmt Ty.denote ι σ} :
    (∀ i acc, ReadOnly (body i acc)) → ReadOnly (.loop n init body)
  | call {gas : CallGas} (target : Expr Ty.denote .address) (sig : Sig) (ether : Ether Ty.denote sig.mutability)
    (xs : Args Ty.denote sig.params) : sig.view = true → ReadOnly (.call target sig ether xs gas)
  | staticCall {gas : CallGas} (xs : Args Ty.denote [.address, .bytes]) : ReadOnly (.staticCall xs gas)
  | immutable : ReadOnly .immutable
  | calldata : ReadOnly .calldata
  | hasCode (account : Expr Ty.denote .address) : ReadOnly (.hasCode account)
  | balance (account : Expr Ty.denote .address) : ReadOnly (.balance account)

/-- A read-only statement stays one where another value is installed, when
its own is found without writing. -/
theorem ReadOnly.given {ι κ : Operand} {τ : Ty} {st : Stmt Ty.denote ι τ} (holds : ReadOnly st)
    {read : Stmt Ty.denote κ ι.ty} (quiet : ReadOnly read) : ReadOnly (st.given read) := by
  induction holds with
  | bind _ _ first rest => exact .bind first rest
  | ite _ _ yes no => exact .ite yes no
  | loop _ body => exact .loop body
  | immutable => exact quiet
  | _ => constructor <;> assumption

/-- A statement that writes no place of a root.  It may call other
accounts; what they do to the root is the oracle's matter. -/
inductive Avoids {ι : Operand} (region : Region) (name : String) :
    {τ : Ty} → Stmt Ty.denote ι τ → Prop where
  | ret {τ} (e : Expr Ty.denote τ) : Avoids region name (.ret e)
  | bind {σ τ} {x : Stmt Ty.denote ι σ} {k : σ.denote → Stmt Ty.denote ι τ} :
    Avoids region name x → (∀ v, Avoids region name (k v)) → Avoids region name (.bind x k)
  | ite {τ} {b : Expr Ty.denote .bool} {t e : Stmt Ty.denote ι τ} :
    Avoids region name t → Avoids region name e → Avoids region name (.ite b t e)
  | load {τ} (r : Ref Ty.denote (.value τ)) : Avoids region name (.load r)
  | store {τ} (r : Ref Ty.denote (.value τ)) (v : Expr Ty.denote τ) :
    r.region ≠ region ∨ r.name ≠ name → Avoids region name (.store r v)
  | revert {τ} (e : ErrorDecl) (xs : Args Ty.denote e.params) :
    Avoids region name (.revert (τ := τ) e xs)
  | panic {τ} (code : Nat) : Avoids region name (.panic (τ := τ) code)
  | emit (e : EventDecl) (xs : Args Ty.denote e.params) : Avoids region name (.emit e xs)
  | loop {σ} {n : Expr Ty.denote .u256} {init : Expr Ty.denote σ}
    {body : U256 → σ.denote → Stmt Ty.denote ι σ} :
    (∀ i acc, Avoids region name (body i acc)) → Avoids region name (.loop n init body)
  | call {gas : CallGas} (target : Expr Ty.denote .address) (sig : Sig) (ether : Ether Ty.denote sig.mutability)
    (xs : Args Ty.denote sig.params) : Avoids region name (.call target sig ether xs gas)
  | staticCall {gas : CallGas} (xs : Args Ty.denote [.address, .bytes]) : Avoids region name (.staticCall xs gas)
  | rawCall {gas : CallGas} (xs : Args Ty.denote [.address, .u256, .bytes]) : Avoids region name (.rawCall xs gas)
  | transfer {gas : CallGas} {status : CallStatus} (target : Expr Ty.denote .address) (amount : Expr Ty.denote .u256) :
    Avoids region name (.transfer target amount gas status)
  | immutable : Avoids region name .immutable
  | calldata : Avoids region name .calldata
  | hasCode (account : Expr Ty.denote .address) : Avoids region name (.hasCode account)
  | balance (account : Expr Ty.denote .address) : Avoids region name (.balance account)

end Stmt
end Omegyu
