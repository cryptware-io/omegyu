# Create a Lean project

Choose the starter to build and deploy the example immediately. Choose the
Lake dependency to add Omegyu to an existing project. Both use the
[Lean toolchain](../lean-toolchain). You can compile and prove contracts
without a native curve library. To run the EVM with gnark-crypto, use the
[native template](../lean/native/README.md) or
[add the provider to your flake](../lean/native/README.md#use-your-own-flake).

## Start with the release archive

Install [Elan](https://lean-lang.org/install/), [Foundry](https://getfoundry.sh/introduction/installation/),
`jq`, and the [GitHub CLI](https://cli.github.com/). Use a published tag from
[Releases](https://github.com/cryptware-io/omegyu/releases). The commands
below use the planned first tag. Until a release is published, use the
checkout instructions below.

```sh
mkdir counter && cd counter
gh release download v0.1.0 --repo cryptware-io/omegyu \
  --pattern 'omegyu-0.1.0-foundry.tar.gz' --pattern SHA256SUMS
sha256sum --check --ignore-missing SHA256SUMS
tar -xzf omegyu-0.1.0-foundry.tar.gz
lake --wfail build Counter
lake env lean --run Main.lean
forge test
```

The archive includes the library source in `vendor/omegyu`, a matching
Lake manifest, and the deployment scripts. You can build from source
without cloning the repository. To use a matching prebuilt Lake archive,
run `lake -d vendor/omegyu unpack /absolute/path/to/archive.tar.gz`
before the build. See [release assets](../ci/README.md).

From this checkout, run `nix develop` and `just foundry` instead. The
project in [foundry](../foundry) uses the local package. Follow the
[deployment walkthrough](../foundry/README.md) from the project directory.

## Create a package with Lake

From a directory outside this repository, create a library.

```sh
lake +leanprover/lean4:v4.36.0 new counter lib
cd counter
```

Append the dependency to `lakefile.toml`.

```toml
[[require]]
name = "omegyu"
git = "https://github.com/cryptware-io/omegyu"
rev = "v0.1.0"
```

For a local checkout, replace both `git` and `rev` with
`path = "../omegyu"`. Point it at the repository root. The same path
syntax works with an extracted source archive.

Run `lake update omegyu` and commit `lake-manifest.json`. Lake looks for a
matching GitHub release build for a tagged Git dependency. If none is
available, Lake builds from source. See
[Lake release builds](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).

## Write and export a contract

Replace the generated `Counter.lean` with [the starter contract](../foundry/Counter.lean).
The interface defines the ABI. `State` declares a persistent word. The
constructor writes the starting count. Each call to `increment` adds one
and reverts on overflow. The final declaration checks the execution gas
ceiling for that method.

Save this file as `Main.lean`.

```lean
import Counter
import Omegyu.Compile.Export

open Omegyu

def main : IO Unit :=
  Compile.writeArtifacts "artifacts" [
    ("Counter", Compile.artifact Counter.contract)]
```

```sh
lake --wfail build Counter +Omegyu.Compile.Export
lake env lean --run Main.lean
jq '.abi, .storageLayout' artifacts/Counter.json
```

Use `.bytecode` for creation. The constructor ABI specifies the arguments
in order. Top-level argument names can be empty. `.deployedBytecode` is a
runtime template. When `.immutableLayout` is present, deployment replaces
the zeroed suffix with the constructor result. Compare the installed code
after applying those values.

## Add Forge scripts

Copy [foundry.toml](../foundry/foundry.toml) and the [script directory](../foundry/script)
to the project. The scripts declare the Foundry cheatcodes they use.
You can run `DeployCounter` with only `Counter.json`.

To include the proxy, add [Upgradeable.lean](../lean/Examples/Upgrades/Upgradeable.lean),
use [the complete exporter](../foundry/Main.lean), and add
`roots = ["Main", "Counter", "Upgradeable"]` under the `Counter` library in
`lakefile.toml`. Rebuild and run the exporter. Copy the [Forge tests](../foundry/test)
and run `forge test` before [deploying and upgrading](../foundry/README.md#deploy-and-initialize-a-proxy).
