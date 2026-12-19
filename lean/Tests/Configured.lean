import Omegyu.Std.ERC.Vault.Proxy
import Omegyu.Logic.Handler
import Omegyu.Std.ERC.ERC1967Proxy.Creation

/-! # Configuration is readable and setup owns its writes -/

namespace Tests.Configured

open Omegyu Omegyu.Std

private def name : String := "Omegyu.Std.Vault.configuration"

example (image : ERC1967Proxy.Image) : Action [U256, Address, Address] Address :=
  fun salt implementation asset =>
    image.create3 (Vault.contract.part.kept name) salt implementation asset

-- An implementation constructor that embeds a value in code cannot serve
-- as the proxy's initializer, even when the arguments match.
/--
error: Application type mismatch: The argument
  Vault.contract.part
has type
  Part (List.map Operand.of Vault.contract.ctorParams) Vault.contract.immutables
-/
#guard_msgs (substring := true) in
example (image : ERC1967Proxy.Image) : Action [U256, Address, Address] Address :=
  fun salt implementation asset =>
    image.create3 Vault.contract.part salt implementation asset

-- The proxy keeps the configuration under a wire-level root.
private def root := Initializable.root Vault.contract.immutables name

-- Give the read its source type once.
private def settings : Action [] Vault.Config := root.ref.load

example : Action [] Address := do
  let options ← settings
  return options.asset

private def readTwice : Method .unit := .procedure "readTwice" [] do
  let _ ← root.ref.load
  let _ ← root.ref.load
  pure ()

private def overwrite : Method .unit := .procedure "overwrite" [] do
  let value ← root.ref.load
  root.ref.set value

private def permits : Permission :=
  Stmt.Protected root.decl (Initializable.Kept root)

-- Check that the proxy installs this permission on its initializer.
example : ({ root := root.decl, entry := permits } : Reservation) ∈
    (Vault.proxy.handler (Initializable.sig [Address])).claims := by
  repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem

example : permits (readTwice.body (V := Ty.denote)) := by respect_storage

example : True := by
  fail_if_success
    have : permits (overwrite.body (V := Ty.denote)) := by respect_storage
  fail_if_success
    have := Vault.contract.part.kept (Root.of Vault.State).name
  fail_if_success
    have := Vault.contract.part.kept Initializable.version.name
  trivial

end Tests.Configured
