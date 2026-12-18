# Execute a Prague fixture

[Corpus.lean](Corpus.lean) checks the case inventory and maps each ID to
a file. [Main.lean](Main.lean) selects IDs and assigns each document to a
worker. A filter with no matches fails. Use [the fixture guide](../../testdata/ethereum/README.md)
to select a case.

- [Input](Input.lean) and [Signed](Signed.lean) read the transaction and
  recover its sender. [Rlp](Rlp.lean) checks the independent encoding vectors.
- [State](State.lean) and [Transition](Transition.lean) provide the starting
  world and execution checks. [Commitment](Commitment.lean) computes roots.
- [Block](Block.lean), [Branches](Branches.lean) and [Reorg](Reorg.lean)
  supply fixture contexts and branch history. [History](History.lean)
  checks the history contract and block hash behavior.

The runner exercises the [Lean EVM](../../Omegyu/Evm/README.md).
It uses [native curves](../../native/README.md) for cryptographic
operations. It doesn't require an RPC endpoint or a separate EVM client.
