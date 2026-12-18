# Develop and test Omegyu

The [root package](../lakefile.toml) exports `Omegyu`. This directory has
a separate [development package](lakefile.toml) that depends on the root
by path. The two packages use the same [toolchain](../lean-toolchain).
Build the module you changed from the repository root.

```sh
git submodule update --init lean/native/gnark-crypto
nix develop
just build Examples.Assets.Escrow.Laws
just build Tests.Export
```

For the public library alone, use `nix develop .#library` and
`lake --wfail build +Omegyu.Compile.Export`. The default shell and CI shell
provide the [native archive](native/README.md) for targets that import
`OmegyuNative`.

## Choose where to work

| Task | Entry point |
| --- | --- |
| Change the public API or a proof | [Library map](Omegyu/README.md) and [compiler guarantees](../docs/architecture.md) |
| Write a contract and its application laws | [Examples](Examples/README.md) and [style](../docs/style.md) |
| Reproduce a regression | [Test driver](Tests/README.md) |
| Replay a Prague transaction | [Fixture guide](testdata/ethereum/README.md) and [curve bindings](native/README.md) |
| Compare gas or inspect the generated code | [Measurement tools](scripts/README.md) and [resource guarantees](../docs/resources.md) |
| Deploy from a separate project | [Foundry starter](../foundry/README.md) |

## Check a change

Use `just check Tests/Export.lean` after building the imports. It checks
the file with warnings as errors. Use `just build Tests.Export` to update
the compiled module. The development package puts its outputs under
`lean/.lake`. The library outputs live under `.lake` at the root.

Run `just artifacts` to export the [example inventory](Artifacts.lean) to
`lean/artifacts/`. For a single contract, use
[Compile.writeArtifacts](Omegyu/Compile/Export.lean) in a small exporter.
Keep generated files out of Git.

[CI](../ci/README.md) builds the complete module sets, including files
outside the umbrella imports. Follow [AGENTS.md](../AGENTS.md) for focused
checks and the conditions for a full local run.
