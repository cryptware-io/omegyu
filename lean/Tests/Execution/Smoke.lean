import Tests.Execution.Rlp
import Tests.Execution.Reorg

/-! Small offline checks for the regular Lean test driver. -/

namespace Tests.Execution

open Lean Omegyu

private def cryptoChecks : Read Unit := do
  let abc := "abc".toUTF8
  expectBytes "SHA-256" (Digest.sha256 abc)
    (← hex "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
  expectBytes "RIPEMD-160" (Digest.ripemd160 abc)
    (← hex "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc")
  let ops := Crypto.Gnark.curves
  let zero := U256.toBytes 0
  let generator := U256.toBytes 1 ++ U256.toBytes 2
  let .ok p := ops.point .bn254 .g1 generator | throw "BN254 generator"
  let .ok identity := p.scale 0 | throw "scalar zero"
  expectBytes "point at infinity" identity.bytes (zero ++ zero)
  let .error .invalid := ops.point .bn254 .g1 (zero ++ U256.toBytes 3)
    | throw "non-member accepted"
  let broken := { ops with add := fun _ _ _ => some .empty }
  let .error .unavailable := Evm.Prague.Precompile.BN254.add broken generator
    | throw "bad foreign response accepted as an EVM outcome"

-- One or more official calls per active Prague native address. Pairing
-- false and invalid points are distinct. The first has a success bit.
private def nativeIds := [
  "tests/prague/eip2537_bls_12_381_precompiles/test_bls12_g1add.py::test_valid[fork_Prague-state_test-associativity_check-]",
  "tests/prague/eip2537_bls_12_381_precompiles/test_bls12_g1msm.py::test_valid[fork_Prague-state_test-all_zero_scalars-]",
  "tests/prague/eip2537_bls_12_381_precompiles/test_bls12_g2add.py::test_valid[fork_Prague-state_test-associativity_check-]",
  "tests/prague/eip2537_bls_12_381_precompiles/test_bls12_g2msm.py::test_valid[fork_Prague-state_test-all_zero_scalars-]",
  "tests/prague/eip2537_bls_12_381_precompiles/test_bls12_pairing.py::test_valid[fork_Prague-state_test-bls_pairing_bilinearity_e(G1,G2)*e(P1,G2)*e(P1+G1,-G2)=1-]",
  "tests/prague/eip2537_bls_12_381_precompiles/test_bls12_map_fp_to_g1.py::test_valid[fork_Prague-state_test-bls_g1map_-]",
  "tests/prague/eip2537_bls_12_381_precompiles/test_bls12_map_fp2_to_g2.py::test_valid[fork_Prague-state_test-bls_g2map_-]",
  "tests/frontier/precompiles/test_ecrecover.py::test_precompiles[fork_Prague-call_opcode_CALL-state_test-valid_signature_1]",
  "tests/ported_static/stPreCompiledContracts2/test_call_sha256_0.py::test_call_sha256_0[fork_Prague-state_test]",
  "tests/frontier/precompiles/test_ripemd.py::test_precompiles[fork_Prague-state_test-oog_False-full block]",
  "tests/frontier/identity_precompile/test_identity.py::test_call_identity_precompile[fork_Prague-state_test-identity_1-call_type_CALL]",
  "tests/byzantium/eip198_modexp_precompile/test_modexp.py::test_modexp[fork_Prague-state_test-EIP-198-case1-mod-even-declared-length-128-bytes]",
  "tests/byzantium/eip196_ec_add_mul/test_ecadd.py::test_valid[fork_Prague-state_test-double_generator-ecadd]",
  "tests/byzantium/eip196_ec_add_mul/test_ecmul.py::test_valid[fork_Prague-state_test-g1x2_256_1_times_two-ecmul]",
  "tests/byzantium/eip196_ec_add_mul/test_ecmul.py::test_invalid[fork_Prague-state_test-not_on_curve_0_3-length_80-ecmul]",
  "tests/byzantium/eip197_ec_pairing/test_ecpairing.py::test_fail[fork_Prague-state_test-one_pair-ecpairing]",
  "tests/byzantium/eip197_ec_pairing/test_ecpairing.py::test_valid[fork_Prague-state_test-fq2_inverse_scalar_16-ecpairing]",
  "tests/istanbul/eip152_blake2/test_blake2.py::test_blake2b[fork_Prague-state_test-valid-false-final-block-flag-call_opcode_CALL]",
  "tests/cancun/eip4844_blobs/test_point_evaluation_precompile.py::test_external_vectors[fork_Prague-state_test-versioned_hash_None-verify_kzg_proof_case_correct_proof_02e696ada7d4631d]",
  "tests/cancun/eip4844_blobs/test_point_evaluation_precompile.py::test_external_vectors[fork_Prague-state_test-versioned_hash_None-verify_kzg_proof_case_incorrect_proof_02e696ada7d4631d]"]

private def stateIds := nativeIds ++ [
  "tests/prague/eip7623_increase_calldata_cost/test_eip_mainnet.py::test_eip_7623[fork_Prague-state_test----type_1]",
  "tests/prague/eip7702_set_code_tx/test_eip_mainnet.py::test_eip_7702[fork_Prague-state_test]",
  "tests/frontier/opcodes/test_blockhash_state_test_recency.py::test_blockhash_zero_out_of_window[fork_Prague-state_test-just_past_256_window]",
  "tests/berlin/eip2929_gas_cost_increases/test_call.py::test_call_insufficient_balance[fork_Prague-state_test]",
  "tests/cancun/eip1153_tstore/test_tstorage_create_contexts.py::test_tstore_rollback_on_failed_create[fork_Prague-state_test-create_opcode_CREATE2]",
  "tests/cancun/eip5656_mcopy/test_mcopy.py::test_mcopy_on_empty_memory[fork_Prague-state_test-empty_memory-length_1-src_0-dest_32]",
  "tests/frontier/opcodes/test_all_opcodes.py::test_constant_gas[fork_Prague-LOG3-state_test]",
  "tests/berlin/eip2930_access_list/test_tx_intrinsic_gas.py::test_tx_intrinsic_gas[fork_Prague-tx_type_1-state_test-below_standard_cost-access_list_12_address_42_keys-data_1_non_zero_byte]"]

/-- Differential control for trie updates. Exercise insertions, erasures,
zero slots and paths that collapse all the way back to the empty root. -/
private def checkSnapshot : Read Unit := do
  let mut base : Evm.World := {}
  for i in [:64] do
    let a : Address := BitVec.ofNat 160 (2 * i)
    base := (base.credit a 1).sstore a 3 11
  let cache ← Trie.snapshot base
  expectBytes "snapshot" cache.root (← Trie.state base)
  let mut changed := base
  for i in [:64] do
    let a : Address := BitVec.ofNat 160 (2 * i)
    changed := { changed with accounts := changed.accounts.erase a }
    if i % 7 == 0 then
      let other := (changed.credit (a+1) 3).sstore (a+2) 3 0
      expectBytes "updated trie" (← cache.state other) (← Trie.state other)
  expectBytes "erased trie" (← cache.state changed) (← Trie.state changed)

private def transactionIds := [
  "tests/prague/eip7702_set_code_tx/test_invalid_tx.py::test_empty_authorization_list[fork_Prague-transaction_test]",
  "tests/frontier/validation/test_transaction_rlp.py::test_valid_reencoded_transaction[fork_Prague-transaction_test]",
  "tests/frontier/validation/test_transaction.py::test_tx_nonce_overflow[fork_Prague-transaction_test]"]

private def blockIds := [
  "tests/berlin/eip2929_gas_cost_increases/test_call.py::test_call_insufficient_balance[fork_Prague-blockchain_test_from_state_test]",
  "tests/cancun/eip4844_blobs/test_excess_blob_gas.py::test_invalid_blob_gas_used_in_header[fork_Prague-new_blobs_0-header_blob_gas_used_131072-blockchain_test_engine-parent_blobs_0]"]

def checkCase (cache : Allocations) (c : Case) (j : Json) : IO Counts := do
  match c.format with
  | .state => IO.ofExcept (stateTest j)
  | .transaction =>
    if ← IO.ofExcept (Signed.check j) then return { admitted := 1 }
    return { rejected := 1 }
  | .wire | .engine | .shared =>
    let genesis ← initial c j cache
    IO.ofExcept (blockchain j genesis (c.format == .wire))
  | .reorg =>
    let genesis ← initial c j cache
    IO.ofExcept (Branches.reorg j genesis)

def smoke : IO Unit := do
  RlpTests.run
  IO.ofExcept cryptoChecks
  IO.ofExcept checkSnapshot
  let ids := stateIds ++ transactionIds ++ blockIds
  let selected := (← cases).filter fun c => ids.contains c.id
  unless selected.size == ids.length do throw (IO.userError "missing execution smoke cases")
  let cache : Allocations ← IO.mkRef {}
  let counts ← IO.mkRef ({} : Counts)
  visit selected fun c value => do
    try
      let result ← checkCase cache c value
      counts.modify (· + result)
    catch e => throw (IO.userError s!"{c.id}: {e}")
  let n ← counts.get
  unless n.executed == stateIds.length && n.admitted == 1 && n.rejected == 4 && n.blocks == 1 do
    throw (IO.userError "incorrect admission counts")
  IO.println s!"Prague: {n.executed} executed, {n.admitted} standalone admission, {n.rejected} rejected, {n.blocks} valid block"

end Tests.Execution
