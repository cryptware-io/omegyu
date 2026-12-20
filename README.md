# Omegyu

Write EVM contracts in Lean 4, prove properties of their handlers, and
compile them to creation and runtime bytecode. The compiler targets Prague,
the execution layer of Pectra.

- [Try the counter in the browser](https://omegyu.cryptware.io/playground/?example=Counter).
- [Start a Lake project](docs/getting-started.md) or [deploy with Foundry](foundry/README.md).
- [Run a Prague transaction with native curve operations](lean/native/README.md).
- [Read the compiler guarantees](docs/architecture.md) and [gas bounds](docs/resources.md).

## Use the package

With Lean 4.36.0, add this dependency to an existing `lakefile.toml`.
Use a published tag. The first release is configured as `v0.1.0`.

```toml
[[require]]
name = "omegyu"
git = "https://github.com/cryptware-io/omegyu"
rev = "v0.1.0"
```

Run `lake update omegyu`, then import `Omegyu` or a
[specific module](lean/Omegyu/README.md). The Git checkout includes
Ethereum fixtures. The [standalone starter](docs/getting-started.md)
bundles the library sources and skips the fixture download.

To run the interpreter with gnark-crypto, add
`omegyu.packages.${system}.native` to your [Nix shell](lean/native/README.md#use-your-own-flake).
Import `OmegyuNative` and pass `Prague.nativeOracle` to `Gas.transact`.
Lake handles linking for executables and `#eval`.

## Work from a checkout

Use Git, Nix 2.27 or later, and the `nix-command` and `flakes` features.
Run these commands from the repository root.

```sh
git submodule update --init lean/native/gnark-crypto
nix develop
just build Examples.Assets.Escrow
just foundry
```

`just foundry` exports the starter artifacts and checks the deployment
scripts locally. To build only the public Lake package, run `nix build`.
The flake also exposes [source archives and Lake builds](nix/README.md).

## What the proofs cover

For a successful compilation, [deployment and call soundness](lean/Omegyu/Compile/Law/Sound.lean)
relate the emitted code to the DSL. The theorems state the assumptions on
the world, storage hashes, resources and external calls.
[Contract laws](lean/Examples/Assets/Escrow/Laws.lean) address application
behavior separately. The [Prague fixtures](lean/testdata/ethereum/README.md)
check the model against specific executions. Review each contract, its
dependencies and its deployment before using it with funds.

## Repository map

| Path | Responsibility |
| --- | --- |
| [lean/Omegyu](lean/Omegyu/README.md) | Public language, compiler, EVM, library and proofs |
| [lean](lean/README.md) | Development workspace and test commands |
| [lean/Examples](lean/Examples/README.md) | Contracts, application laws and Solidity comparisons |
| [lean/Tests](lean/Tests/README.md) | Compiler regressions and Ethereum execution tests |
| [lean/native](lean/native/README.md) | Native curve arithmetic for the EVM interpreter |
| [lean/scripts](lean/scripts/README.md) | Measurement and interoperability tools |
| [foundry](foundry/README.md) | Standalone project, deployment scripts and tests |
| [web](web/README.md) | Documentation, playground and source browser |
| [nix](nix/README.md) and [ci](ci/README.md) | Reproducible packages, checks and releases |
| [docs](docs/README.md) | Guides for authors and maintainers |

## Contribute

Read the [contributing guide](CONTRIBUTING.md) for signing requirements,
commit messages and pull requests.

## License

Omegyu uses the [GNU General Public License, version 3 only](LICENSE)
(`GPL-3.0-only`). See the [copyright notice](COPYRIGHT). Third-party code
and test data retain their own licenses.
