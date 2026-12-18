import Tests.Gas.Transaction
import Tests.Gas.Loops
import Examples.Access.Quorum.Laws
import Omegyu.Std.Finance.AMM
import Omegyu.Std.ERC.Token
import Omegyu.Std.ERC.Vault
import Tests.Lending

/-!
# Measure emitted code under Prague

Run `lake env lean --run scripts/Optimise.lean` at each revision with the
same toolchain. Times cover compilation alone. Each repeat starts in the
settled world of the first call with a fresh transaction access list.
-/

open Omegyu Omegyu.Std Evm Gas Tests.Gas.Transaction

private def callData (sig : Sig) (args : List U256) : ByteArray :=
  (Omegyu.Request.method sig args).data

private def encode (sig : Sig) (args : Values sig.params) : ByteArray :=
  callData sig (Values.encode sig.params args)

/-- Detect a silent fallback to raw code separately from compilation
time. Check the constructor against the size of the chosen runtime. -/
private def checkImages (c : Contract) (p : Compile.Compiled) : Except String Unit := do
  let image := fun source size => do
    let (program, scratch) ← Compile.lowered (Compile.slots c) source
    let (raw, _) ← Compile.Emit.emittedChecked program scratch size
    let candidate := Compile.Assembly.optimise raw
    unless Compile.Assembly.Check.check raw candidate do
      throw s!"assembly validation rejected a candidate for {c.name}"
    assemble candidate
  let runtime ← image (Compile.runtime c) 0
  let init ← image (Compile.creation c runtime.size) runtime.size
  unless runtime == p.runtime && init ++ runtime == p.creation do
    throw s!"unexpected installed image for {c.name}"

private def measureCode (c : Contract) : IO Compile.Compiled := do
  let start ← IO.monoMsNow
  let p ← IO.ofExcept (Compile.compile c)
  let ms := (← IO.monoMsNow) - start
  IO.ofExcept (checkImages c p)
  IO.println s!"{c.name} runtime {p.runtime.size} creation {p.creation.size} compile_ms {ms}"
  return p

private def send (world : Evm.World) (to : Option Address) (data : ByteArray)
    (amount : U256 := 0) (label := "") : IO (Evm.World × Address) := do
  let t := { tx to data with value := amount, gas := 15000000 }
  let r ← IO.ofExcept (Tests.Gas.Transaction.run world t)
  unless r.success do throw <| IO.userError s!"{label} failed at {r.gasUsed}"
  unless label.isEmpty do
    let installed := r.settled.account r.target
    let writes := r.events.filter fun
      | .instruction 0 pc .. =>
        (if to.isNone then data else installed.code).data[pc]? == some 0x55
      | _ => false
    IO.println <| s!"  {label} gas {r.gasUsed} intrinsic {t.intrinsic} execution {r.events.gross}" ++
      s!" refund {r.refund} floor {r.floorAdjustment} stack {r.stack} memory {r.memory}" ++
      s!" installed {installed.code.size} stores {writes.length} slots {installed.storage.size}"
  return (r.settled, r.target)

private def deploy (p : Compile.Compiled) (w := initial) (args : List U256 := []) :
    IO (Evm.World × Address) :=
  send w none (p.creation ++ wordBytes args) 0 "deploy"

private def twice (installed : Evm.World × Address) (data : ByteArray) (value : U256 := 0) :
    IO Unit := do
  let (w, a) := installed
  let (w, _) ← send w (some a) data value "first"
  let _ ← send w (some a) data value "repeat"

private def approve (w : Evm.World) (token spender : Address) : IO Evm.World := do
  let data := encode IERC20.approve.sig (spender, BitVec.allOnes 256, ())
  return (← send w (some token) data).1

open Examples.Quorum in
def main : IO Unit := do
  let totals ← measureCode Examples.ExplicitLayout.contract
  twice (← deploy totals) (callData Examples.ExplicitLayout.ITotals.add.sig [17])
  let wrapped ← measureCode Examples.Wrapped.contract
  twice (← deploy wrapped) (callData Examples.Wrapped.IWrapped.deposit.sig []) 1000
  let loops ← measureCode Tests.Gas.Loops.contract
  twice (← deploy loops) (Tests.Gas.Loops.input (List.replicate 32 7))
  let quorum ← measureCode Examples.Quorum.contract
  let policy := treasury sender 22 33 44
  twice (← deploy quorum initial (Values.encode [Ty.of Council] (toVal policy, ())))
    (encode IERC1271.isValidSignature.sig (123, [], ()))
  let token ← measureCode Token.contract
  let (w, a) ← deploy token initial [10000000000]
  twice (w, a) (callData IERC20.transfer.sig [0xb0b, 10])
  let vault ← measureCode Vault.contract
  let (v, b) ← deploy vault w [a.toWord]
  twice (← approve v a b, b) (encode IERC4626.deposit.sig (1000, sender, ()))
  let (w, other) ← send w none (token.creation ++ wordBytes [10000000000])
  let (x, y) := if a < other then (a, other) else (other, a)
  let pool ← measureCode AMM.contract
  let pair := AMM.Pair.mk x y AMM.Curve.product.val
  let (s, p) ← deploy pool w (Values.encode [Ty.of AMM.Pair] (toVal pair, ()))
  let s ← approve (← approve s x p) y p
  let (s, _) ← send s (some p) (callData AMM.IPool.seed.sig [1000000, 3000000, 100])
  twice (s, p) (encode AMM.IPool.swapXForY.sig (10000, 1, 100, toVal AMM.Certificate.product, ()))
  let lending ← measureCode Lending.contract
  let oracle ← IO.ofExcept (Compile.compile Tests.Lending.oracle)
  let (w, feed) ← send w none oracle.creation
  let params : Lending.Parameters := { Tests.Lending.p with
    loanToken := x, collateralToken := y, oracle := feed }
  let (s, m) ← deploy lending w (Values.encode [Ty.of Lending.Parameters] (toVal params, ()))
  twice (← approve s x m, m) (encode Lending.IMarket.supply.sig (1000, 0, 0, sender, ()))
