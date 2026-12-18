import OmegyuNative

open Omegyu Omegyu.Evm Omegyu.Evm.Gas Omegyu.Std.Precompile

/-- Adding the point at infinity must return the original BN254 generator. -/
def main : IO Unit := do
  let generator := U256.toBytes 1 ++ U256.toBytes 2
  let infinity := U256.toBytes 0 ++ U256.toBytes 0
  let tx : Envelope := {
    sender := 0x1234
    to := some Target.bn254Add.address
    gas := 100_000
    data := generator ++ infinity }
  let .ok receipt := transact Prague.nativeOracle tx {} {}
    | throw (IO.userError "The interpreter couldn't execute the transaction.")
  let .returned output _ _ := receipt.answer.result
    | throw (IO.userError "BN254 addition failed.")
  unless output == generator do
    throw (IO.userError "BN254 addition returned an unexpected point.")
  IO.println s!"BN254 addition returned the generator and used {receipt.gasUsed} gas."
