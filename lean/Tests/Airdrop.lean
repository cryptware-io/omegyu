import Examples.Assets.Airdrop.Laws
import Omegyu.Std.ERC.Token
import Tests.Gas.Calls

/-!
# Relayed claims against an actual ERC-20

The reference root and paths came from @openzeppelin/merkle-tree 1.0.8,
using StandardMerkleTree.of with the three rows below.
The control passed. Subtracting one from the fixed charge in the
conclusion broke `claim_bound`.
-/

namespace Tests.Airdrop

open Omegyu Omegyu.Std Examples.Airdrop
open Tests.Gas.Transaction

/-- Arbitrary claims, including invalid Merkle proofs, pay at most the
frozen local price for their length and the largest token response. -/
theorem claim_bound {q} (_ok : certified = .ok q)
    (index : U256) (account : Address) (amount : U256) (proof : List U256)
    (le : proof.length ≤ 32) :
    let data := (Request.method IAirdrop.claim.sig
      (Values.encode IAirdrop.claim.sig.params (index, account, amount, proof, ()))).data
    Compile.WordBound contract q.program .prague .replies (· = data)
      { fixed := 30_415 + 788 * proof.length, rate := 3, memory := 12 + 8 * proof.length,
        stack := 31 } := by
  let m : Resources.Measure := { offset := 132, pointers := [(100, 128)] }
  let args : Values IAirdrop.claim.sig.params := (index, account, amount, proof, ())
  have wire : Values.encode IAirdrop.claim.sig.params args =
      index :: account.toWord :: amount :: 128 :: BitVec.ofNat 256 proof.length :: proof := by
    change Values.encode [.u256, .address, .u256, .array .bytes32] _ = _
    simp [Values.encode, Values.heads, Values.tails, Ty.dynamic, Ty.abi, Ty.encode,
      Abi.sequence, Ty.u256, Ty.bytes32, args]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    clear le
    induction proof with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.flatten_cons, List.singleton_append]
      rw [ih]
      rfl
  have same : Resources.Cell.totals (32 : Resources.Bounds).arity [(0, proof.length)] =
      [proof.length] := by
    change Resources.Cell.totals 1 _ = _
    simp [Resources.Cell.totals, List.range_succ]
  have h := q.inputs (sig := IAirdrop.claim.sig) (sizes := 32)
    (price := fun n => { fixed := 30_415 + 788 * n, rate := 3, memory := 12 + 8 * n, stack := 31 })
    (v := .replies) (parameter := .auto) List.mem_cons_self args
    (l := Resources.Layout.single m 32) (xs := [(0, proof.length)]) rfl
  rw [same] at h
  apply h
  · rw [wire]
    have lo : (32 : Resources.Span).lo = 0 := rfl
    have hi : (32 : Resources.Span).hi = 32 := rfl
    simp [Resources.Layout.single, Resources.Walk.Encodes, Resources.Span.Contains,
      Resources.Measure.WordAt, m, lo, hi]
    omega
  · rw [wire, Request.data, ByteArray.size_append, size_selectorBytes, size_wordBytes]
    simp only [List.length_cons]
    omega

private def allocations : Array (U256 × Address × U256) :=
  #[(0, 0xa11ce, 100), (1, 0xb0b, 75), (257, 0xca401, 50)]

private def root : U256 :=
  0x5ae8c0a33bcb872995d1594f671ee3b547ba3e64911c313485a62b41784af43d

-- The policy diagram varies one input at a time. The handler checks
-- the amount against the Merkle leaf in the transaction test below.
private def permits (to : Address) (wei : U256) (sig : Sig) : Bool :=
  let c := (default : Context).withImmutable contract (⟨42, root⟩ : Config)
  @decide ((contract.runtime.forCall IAirdrop.claim.sig (0, 0, 0, [], ()) c).methodsAllowed to wei sig) (by
    change Decidable (to = (c.immutable Config).token ∧ wei = 0 ∧ sig ∈ [IERC20.transfer.sig])
    infer_instance)

#guard permits 42 0 IERC20.transfer.sig
#guard !permits 43 0 IERC20.transfer.sig
#guard !permits 42 0 IERC20.approve.sig
#guard !permits 42 1 IERC20.transfer.sig

private def paths : Array (List U256) := #[
  [0x5b72b9e9d9b28d8c7c2c6ed4e735029b8bc7c8b52b5760cf3741690436183c2e],
  [0x50739b41fc59dd324e43b88867eb1e7f6c5c6da97382396f30d765b85a3e9298,
   0xbcee80fe382df2278eaa5c0833bf979e230db5afab3722dca8ee42401a89d53a],
  [0x8983b123802b26a4a1b7b85acd99781f4eccb89c8941e99d8b4669ad45a639e1,
   0xbcee80fe382df2278eaa5c0833bf979e230db5afab3722dca8ee42401a89d53a]]

def scenario : Test := {
  name := "Airdrop: OpenZeppelin proofs, relayed transfers, rollback and replay"
  check := do
    let some t := distribution? allocations | throw "missing tree"
    let none := distribution? (allocations.push (1, 0x111, 120)) | throw "duplicate index"
    expect "OpenZeppelin root" t.root root
    for (i, account, amount) in allocations, path in paths do
      let leaf := entitlement i account amount
      expect "OpenZeppelin path" (t.prove? leaf) (some path)
    let token ← Compile.compile Token.contract
    let asset ← Gas.Transaction.run initial
      { tx none (token.creation ++ wordBytes [225]) with gas := 6000000 }
    expect "token" asset.success true
    let p ← Compile.compile contract
    let d ← Gas.Transaction.run asset.settled
      (tx none (p.creation ++ wordBytes [asset.target.toWord, root]))
    expect "deployed" d.success true
    let drop := d.target
    let claim (world : Evm.World) (i : U256) (account : Address) (amount : U256)
        (proof : List U256) (ok : Bool) :=
      Gas.invoke world drop IAirdrop.claim.sig (i, account, amount, proof, ())
        (if ok then some [] else none)
    let w ← Gas.invoke d.settled drop IAirdrop.token.sig () (some [asset.target.toWord])
    let w ← Gas.invoke w drop IAirdrop.merkleRoot.sig () (some [root])
    let w ← claim w 0 0xa11ce 100 paths[0]! false
    let w ← Gas.invoke w drop IAirdrop.isClaimed.sig (0, ()) (some [0])
    let w ← Gas.invoke w asset.target IERC20.transfer.sig (drop, 225, ()) (some [1])
    let w ← claim w 0 sender 100 paths[0]! false
    let w ← claim w 0 0xa11ce 101 paths[0]! false
    let w ← claim w 1 0xa11ce 100 paths[0]! false
    let mut world := w
    for (i, account, amount) in allocations, path in paths do
      world ← claim world i account amount path true
      world ← claim world i account amount path false
      world ← Gas.invoke world drop IAirdrop.isClaimed.sig (i, ()) (some [1])
      world ← Gas.invoke world asset.target IERC20.balanceOf.sig (account, ()) (some [amount])
    expect "two bitmap buckets" (world.account drop).storage.size 2
    let _ ← Gas.invoke world asset.target IERC20.balanceOf.sig (drop, ()) (some [0])
    pure () }

end Tests.Airdrop
