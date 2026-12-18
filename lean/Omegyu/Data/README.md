# Shared data formats

[Word](Word.lean) defines fixed-width arithmetic. [LittleEndian](LittleEndian.lean)
and [Hex](Hex.lean) handle byte and text representations. [Rlp](Rlp.lean)
and its [supporting modules](Rlp) handle recursive length prefix encoding.
[Precompile](Precompile.lean) and [BN254](BN254.lean) provide shared data
for cryptographic calls.

Specify byte order, size limits and rejection of malformed inputs alongside
each codec. Keep Solidity ABI logic in [Lang.Abi](../Lang/Abi.lean).
Use the [RLP vectors](../../testdata/ethereum/README.md#check-rlp) for
independent examples.
