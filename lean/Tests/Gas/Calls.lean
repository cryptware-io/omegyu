import Tests.Gas.Transaction

/-! # Typed transactions with checked return data -/

namespace Tests.Gas

open Omegyu Evm Evm.Gas

def invoke (world : Evm.World) (to : Address) (sig : Sig) (args : Values sig.params)
    (expected : Option (List U256)) : Except String Evm.World := do
  let data := (Omegyu.Request.method sig (Values.encode sig.params args)).data
  let r ← Transaction.run world (Transaction.tx (some to) data)
  match r.answer.result.visible, expected with
  | .returned output, some words =>
    expect sig.name output.data (wordBytes words).data
  | .reverted _, none => pure ()
  | _, _ => throw s!"unexpected outcome of {sig.name}"
  return r.settled

end Tests.Gas
