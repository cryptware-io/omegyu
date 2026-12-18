import Examples.Access.Quorum.Laws
import Tests.Gas.Transaction

/-! # ERC-1271 committee approvals across Prague transactions -/

namespace Tests.Quorum

open Omegyu Omegyu.Evm.Gas Examples.Quorum
open Tests.Gas.Transaction

private def deploy (p : Compile.Compiled) (q : Council) : Envelope :=
  let args := wordBytes (Values.encode [Ty.of Council] (toVal q, ()))
  tx none (p.creation ++ args)

private def approve (to : Address) (who : Address) (digest : U256) : Envelope :=
  { tx (some to) (Omegyu.Request.method IApprovals.approveHash.sig [digest]).data with sender := who }

private def verify (to : Address) (digest : U256) (proof : Bytes) : Envelope :=
  let sig := Omegyu.Std.IERC1271.isValidSignature.sig
  tx (some to) (Omegyu.Request.method sig (Values.encode sig.params (digest, proof, ()))).data

def scenario : Test := { name := "Quorum: nested approval, replacement and revocation", check := do
  let p ← Compile.compile contract
  for bad in [Council.quorum 0 [], .quorum 1 [], .quorum 1 [.signer 0 1],
      .quorum 1 [.signer sender 0], .quorum 1 [.committee (.quorum 2 [.signer sender 1]) 1]] do
    expect "invalid policy" (← Gas.Transaction.run initial (deploy p bad)).success false
  let w := [22, 33, 44, 55].foldl (fun w a => w.credit a (10^18)) initial
  let d ← Gas.Transaction.run w (deploy p (treasury sender 22 33 44))
  expect "deployed" d.success true
  expect "packed policy" (d.settled.account d.target).storage.size 8
  let rejected ← Gas.Transaction.run d.settled (approve d.target 55 123)
  expect "outsider" rejected.success false
  let yes := wordBytes [0x1626ba7e <<< 224]
  let no := wordBytes [0xffffffff <<< 224]
  let sign := approve d.target
  let test := verify d.target
  let mut world := rejected.settled
  for (t, expected) in [
      (test 0 [], no), (sign sender 123, .empty), (sign 22 123, .empty), (test 123 [], no),
      (sign 33 123, .empty), (test 123 [], yes), (test 123 [1], no), (test 321 [], no),
      (sign sender 321, .empty), (sign 44 123, .empty), (test 123 [], no),
      (sign sender 123, .empty), (test 123 [], yes), (sign sender 0, .empty), (test 123 [], no)] do
    let r ← Gas.Transaction.run world t
    let .returned data := r.answer.result.visible | throw "unexpected failure"
    expect "return data" data.data expected.data
    world := r.settled }

end Tests.Quorum
