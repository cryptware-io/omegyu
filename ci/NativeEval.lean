import OmegyuNative

open Omegyu

-- The Lean evaluator must distinguish a rejected point from a malformed request.
#eval show IO Unit from do
  let member := Crypto.Gnark.curves.member .bn254 .g1
  let x := U256.toBytes 1
  unless member (x ++ U256.toBytes 2) == some true do
    throw (IO.userError "The evaluator rejected the BN254 generator.")
  unless member (x ++ U256.toBytes 3) == some false do
    throw (IO.userError "The evaluator accepted a point outside the curve.")
  unless member x == none do
    throw (IO.userError "The evaluator decoded a truncated point.")
