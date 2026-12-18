import Lean.Data.Json
import Omegyu.Std.ERC.Vault.Law.Resources

/-! Publish the bounds from the same declaration readers can check in the guide. -/

open Lean Omegyu Omegyu.Std Evm.Gas

private def price (entry : Sig × FrameCost) : Json :=
  let (sig, cost) := entry
  let target := match Vault.Pricing.operation sig with
    | .collect => IERC20.transferFrom.sig.name
    | .send => IERC20.transfer.sig.name
    | .none => ""
  Json.mkObj [("method", toJson sig.name), ("child", toJson target),
    ("local", toJson cost.own.localGas), ("children", toJson cost.children.gas),
    ("gas", toJson cost.bound.total.gas), ("memory", toJson cost.bound.total.memory),
    ("stack", toJson cost.bound.total.stack)]

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Expected the path for the vault prices")
  let p ← IO.ofExcept Omegyu.Std.Vault.certified
  let data := Json.mkObj [("methods", toJson (p.table.rows.map price)),
    ("replyWords", toJson p.payments.collect.price.bound.reply)]
  IO.FS.writeFile file data.compress
