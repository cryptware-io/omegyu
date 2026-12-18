# Ethereum execution fixtures

The [execution-specs v21.0.3 archive](https://github.com/ethereum/execution-specs/releases/download/tests%40v21.0.3/fixtures.tar.gz)
has SHA-256
`46bd48fb71a23da084218fe856fe442ab0c8d00c85c1c1aead0d2a965804fd24`.
[Prague](Prague) contains all 63,754 entries whose fork is `Prague`,
the execution layer of [Pectra](https://eips.ethereum.org/EIPS/eip-7600).
The selection includes earlier tests run under Prague rules. Cross-fork
transition tests use other labels.

[The index](Prague/index.jsonl) lists one case per line, sorted by file
path and ID. The 9,747 JSON files include 428 shared Engine X allocations.
They retain the paths under the release's `fixtures/` directory and the
[CC0 dedication](Prague/LICENSE.md). Signing keys in these public test
vectors belong only in tests. Never fund or reuse them.

| Format | Cases |
| --- | ---: |
| `state_test` | 13,919 |
| `transaction_test` | 94 |
| `blockchain_test` | 16,540 |
| `blockchain_test_engine` | 16,559 |
| `blockchain_test_engine_x` | 16,559 |
| `blockchain_test_engine_reorg` | 83 |

## Reproduce the Prague run

In the [development shell](../../README.md), run these commands from
`lean/`. This example selects the transaction nonce overflow case.

```sh
lake --wfail build fixtures
.lake/build/bin/fixtures list transaction_test
.lake/build/bin/fixtures run transaction_test test_tx_nonce_overflow
```

Use another ID or substring to select a different case. Each additional
filter narrows the selection. The [full CI run](../../../ci/prague.sh) verifies the
index, smoke checks and history before running every case. It fails on
a missing, duplicated or mismatched case. An execution can occur in
several formats, so the number of cases differs from the transaction count.
These inputs test [transaction execution](../../Tests/Execution/README.md).
They don't prove equivalence with a client or test block production.

## Check RLP

Run `.lake/build/bin/fixtures rlp`. [RLPTests](RLPTests) contains the
[ethereum/tests RLP directory](https://github.com/ethereum/tests/tree/c67e485ff8b5be9abc8ad15345ec21aa22e290d9/RLPTests)
at `c67e485ff8b5be9abc8ad15345ec21aa22e290d9` and its [license](RLPTests/LICENSE).
The only edit removes trailing whitespace in `RandomRLPTests/example.json`.
