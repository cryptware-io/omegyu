import Omegyu.Dsl.Notation

/-!
# An entry lock

A flag in transient storage that is set while a method runs.  A method that
holds it cannot be entered again before it returns, whoever it calls in
between; the flag is in transient storage, so it is clear at the start of
every transaction and costs no persistent write.

`holding` is the lock around some code.  `mutations` and `all` are policies:
applied to a module or a contract they put the lock around every method, so
none is left out.  Under `mutations` views run freely; under `all` a view
also refuses to run while the lock is held, which keeps a caller from
reading state a method has half written.

The lock's root is the user's choice, so two contracts' parts can share one
lock or keep two.
-/

namespace Omegyu.Std.Lock

open Omegyu.Dsl

/-- The lock's error. -/
inductive Error where
  | Reentered
  deriving Errors

/-- The lock the policies use unless given another: a flag in transient
storage. -/
def default : Root (.value .bool) := { name := "Omegyu.Std.Lock.entered", region := .transient }

variable {ι : Operand} {V : Ty → Type}

/-- Goes on only while the lock is free. -/
def whenFree (lock : Root (.value .bool)) : Code V ι Unit := do
  let held ← lock.ref.load
  require !held else Error.revert .Reentered

/-- Runs the code with the lock held, and releases it after. -/
def holding (lock : Root (.value .bool)) (body : Code V ι α) : Code V ι α := do
  whenFree lock
  lock.ref ≔ true
  let result ← body
  lock.ref ≔ false
  return result

/-- Runs the code only while the lock is free. -/
def unheld (lock : Root (.value .bool)) (body : Code V ι α) : Code V ι α := do
  whenFree lock
  body

/-- A protected lock can only be touched by its complete operations.
The body inside the lock cannot read, overwrite or delegate the flag. -/
inductive Access (lock : Root (.value .bool)) : Permission where
  | write {ι τ} (st : Stmt Ty.denote ι τ) : Stmt.Private lock.decl st →
      Access lock ((Wrap.ofCode (holding lock)).apply st)
  | view {ι τ} (st : Stmt Ty.denote ι τ) : Stmt.Private lock.decl st →
      Access lock ((Wrap.ofCode (unheld lock)).apply st)

def reservation (lock : Root (.value .bool)) : Reservation :=
  { root := lock.decl, entry := Stmt.Protected lock.decl (Access lock), single := false }

/-- Every method that may write holds the lock; views run freely. -/
def mutations (lock : Root (.value .bool) := default) : Policy ι where
  fields := [lock.decl]
  claims := [reservation lock]
  errors := Errors.decls Error
  write := .ofCode (holding lock)

/-- Every method that may write holds the lock, and no view runs while it
is held. -/
def all (lock : Root (.value .bool) := default) : Policy ι where
  fields := [lock.decl]
  claims := [reservation lock]
  errors := Errors.decls Error
  view := .ofCode (unheld lock)
  write := .ofCode (holding lock)
  quiet _ holds :=
    .bind (.load _) fun _ => .ite (.bind holds fun _ => .ret _) (.revert _ _)

end Omegyu.Std.Lock
