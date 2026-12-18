import Omegyu.Std.ERC.Vault.Proxy
import Omegyu.Logic.Handler
import Omegyu.Std.ERC.ERC1967Proxy.Creation

/-! # Configuration is readable and setup owns its writes -/

namespace Tests.Configured

open Omegyu Omegyu.Std

example (image : ERC1967Proxy.Image) : Action [U256, Address, Address] Address :=
  fun salt implementation asset => image.create3 Vault.plan salt implementation asset

-- The proxy exposes a wire-level root. Give the read its source type once.
private def settings : Action [] Vault.Config := Vault.config.root.ref.load

example : Action [] Address := do
  let options ← settings
  return options.asset

private def readTwice : Method := .procedure "readTwice" [] do
  let _ ← Vault.config.root.ref.load
  let _ ← Vault.config.root.ref.load
  pure ()

private def overwrite : Method := .procedure "overwrite" [] do
  let value ← Vault.config.root.ref.load
  Vault.config.root.ref.set value

private def permits : Permission :=
  Stmt.Protected Vault.config.root.decl Vault.config.Access

-- Check that the proxy installs this permission on its initializer.
example : ({ root := Vault.config.root.decl, entry := permits } : Reservation) ∈
    (Vault.proxy.handler Vault.plan.sig).claims := by
  repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem

example : permits (readTwice.body (V := Ty.denote)) := by respect_storage

example : True := by
  fail_if_success
    have : permits (overwrite.body (V := Ty.denote)) := by respect_storage
  fail_if_success
    have : Initializable.Config Vault.contract := { name := (Root.of Vault.State).name }
  fail_if_success
    have : Initializable.Config Vault.contract := { name := Initializable.version.name }
  trivial

end Tests.Configured
