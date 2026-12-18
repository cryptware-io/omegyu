# Measurement and comparison tools

Run these tools from `lean/` in the [development shell](../README.md).
Keep outputs in ignored build directories. Check a script's imports with
`lake env lean -DwarningAsError=true scripts/Compare.lean`.

| Task | Entry point |
| --- | --- |
| Inspect compiled examples and optimization | [Compare](Compare.lean) and [Optimise](Optimise.lean) |
| Check resource certificates | [ProveBounds](ProveBounds.lean), [ProveGas](ProveGas.lean), [ProveLoops](ProveLoops.lean), [ProveNative](ProveNative.lean) |
| Measure transactions | [Meter](Meter.lean), [offline Geth comparison](meter.py), [native gas](NativeGas.lean) |
| Compare Solidity and Lean contracts | [Interop](interop.sh) and [reference caller](Interop.sol) |
| Check ERC interfaces and editor support | [ERC checks](check-erc.py) and [language server checks](lsp-check.py) |

The Python examples use [local chain helpers](local_chain.py) where
applicable. Keep any client comparison on a disposable local chain.
The [fixture runner](../Tests/Execution/README.md) is independent of
these tools. Compare measurements under the same fork and transaction
conditions. See [resource guarantees](../../docs/resources.md) for how
to interpret a certificate.
