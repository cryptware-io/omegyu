import Tests.Gas.Fork
import Tests.Gas.Transaction

/-!
# Hardfork selection through compilation and transaction execution

Use the same synthetic revision as the metered interpreter tests.
The optimizer may change the bytes. Both parts must still be accepted
on the selected target.
-/

namespace Tests.CompileFork

open Omegyu Evm Evm.Gas Compile

def target : Target :=
  (Target.restrict (· != 0x4a)).retarget Gas.Fork.revision rfl rfl

private def wide : Array Instr :=
  #[.op (.pushWord (0xa9059cbb <<< 224)), .op (.push 0 0), .op .mstore, .op .stop]

private def price : Test where
  name := "target deposit and operation prices reach both optimizers"
  check := do
    let base ← assembled wide
    let changed ← assembled wide target
    unless base.size == 11 && changed.size == 36 do
      throw s!"wide literal occupies {base.size} and {changed.size} bytes"
    let prices := outlinePrices target.fork
    unless prices.deposit == 17 && prices.callGas == 27 do throw "wrong outlining prices"
    let gas := (Assembly.polarities target.fork #[.op .iszero]).1.extra.gas
    unless gas == 80 do throw "wrong branch price"

private def activation : Test where
  name := "check actual instruction positions and skip immediates"
  check := do
    let bytes ← assembled #[.op (.push 1 0x4a), .op (.push 0 0), .op .sstore, .op .stop] target
    unless bytes == ⟨#[0x60,0x4a,0x5f,0x55,0]⟩ do throw "lost PUSH1 data"
    let code := #[Instr.op .address, .op .blobbasefee, .op .sstore, .op .stop]
    let _ ← assembled code
    unless (assembled code target).toOption.isNone do throw "accepted disabled BLOBBASEFEE"

private def use (t : Target) : Except String (List Nat) := do
  let image ← compile Examples.ExplicitLayout.contract (target := t)
  let deploy := Gas.Transaction.tx none image.creation
  let .ok first := transact (simulate t.fork) deploy {} Gas.Transaction.initial
    | throw "rejected deployment"
  unless first.success && (first.settled.account first.target).code == image.runtime do
    throw "wrong installed code"
  let input := (Omegyu.Request.method Examples.ExplicitLayout.ITotals.add.sig [17]).data
  let add := Gas.Transaction.tx (some first.target) input
  let .ok second := transact (simulate t.fork) add {} first.settled | throw "rejected first call"
  let .ok third := transact (simulate t.fork) add {} second.settled | throw "rejected repeat call"
  unless second.success && third.success do throw "call failed"
  return [image.creation.size, image.runtime.size, first.gasUsed, second.gasUsed, third.gasUsed]

private def execution : Test where
  name := "compile, install and call on the selected target"
  check := do
    let base ← use .prague
    let changed ← use target
    unless base == [334,314,121221,43874,26774] do throw s!"Prague {base}"
    unless changed == [438,418,67043,43833,26733] do throw s!"test revision {changed}"

def tests : List Test := [price, activation, execution]

end Tests.CompileFork
