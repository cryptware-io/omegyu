# Cryptographic operations

[Digest](Digest.lean), [Keccak](Keccak.lean), [Blake2](Blake2.lean) and
[ModExp](ModExp.lean) provide Lean computations. [Curves](Curves.lean)
defines the operations that the EVM can request from a curve provider.
Import [OmegyuNative](../../OmegyuNative.lean) for the
[gnark-crypto provider](../../native/README.md).

Keep precompile addresses, tariffs, wire formats and failure rules in
[the Prague implementation](../Evm/Prague/Precompile.lean). Contract
authors use [Std.Crypto](../Std/Crypto) to emit calls. State the assumed
cryptographic properties separately from the results of test vectors.
