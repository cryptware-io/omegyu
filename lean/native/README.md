# Run the EVM with gnark-crypto

Import [OmegyuNative](../OmegyuNative.lean) to run transactions with
`Prague.nativeOracle`. Lake links the curve library into your executable
and loads it for `#eval`. Writing a contract, proving its laws, and
exporting bytecode work with `import Omegyu` alone.

## Start a project

Use Nix 2.27 or later with flakes and `nix-command` enabled. From an empty
directory, initialize the [native template](../../nix/native-template).
The command uses the planned `v0.1.0` release.

```sh
nix flake init -t 'git+https://github.com/cryptware-io/omegyu?ref=refs/tags/v0.1.0&submodules=1#native'
nix develop -c lake exe replay
```

Before publication, run the same example from an Omegyu checkout with
the [submodule](../../.gitmodules) initialized.

```sh
nix build --no-link -L .#checks.x86_64-linux.native
```

Use `aarch64-linux` or `aarch64-darwin` in place of `x86_64-linux` on Arm.
[Main.lean](../../nix/native-template/Main.lean) sends a Prague transaction
to the BN254 addition precompile. It checks that adding the point at
infinity returns the generator, then prints the gas charged for that input.

Commit `flake.lock` and `lake-manifest.json`. The flake pins both the Lean
sources and the native archive. The shell links the sources at
`.lake/omegyu-src`. Lake's `copy = true` gives the project a writable copy
under `.lake/packages`. After updating the flake input, run
`nix develop -c lake update omegyu` to refresh that copy.

## Use your own flake

If your project already [requires Omegyu](../../docs/getting-started.md#create-a-package-with-lake),
add Omegyu to your flake inputs at the same revision.

```nix
inputs.omegyu.url = "git+https://github.com/cryptware-io/omegyu?ref=refs/tags/v0.1.0&submodules=1";
```

To try a local checkout before publication, use
`git+file:///absolute/path/to/omegyu?submodules=1` for the input URL.
Bind `omegyu` in `outputs`. Add one package to your existing `pkgs.mkShell`.
Here, `system` is the host platform.

```nix
packages = [ omegyu.packages.${system}.native ];
```

To use the flake as the only pin, use
`inputsFrom = [ omegyu.devShells.${system}.native ];` in your shell and
copy the [template's Lake dependency](../../nix/native-template/lakefile.toml).
This also works offline once Nix has the inputs.

In your executable, import the provider and pass the oracle to the
[transaction interpreter](../Omegyu/Evm/Gas/Transaction.lean).

```lean
import OmegyuNative

open Omegyu.Evm

#check Gas.transact Prague.nativeOracle
```

Use `lake exe` for an executable and `lake lean File.lean` for a file with
`#eval`. The latter asks Lake to load the native plugin. Running
`lake env lean --run` directly skips that setup.

## Maintain the bindings

[The binding package](lakefile.lean) tracks the archive in
`OMEGYU_CURVES` as a Lake build input. The [Nix setup hook](../../nix/native.sh)
sets it to the absolute path of `libomegyu_curves.a` and supplies the
pinned Lean toolchain. The [ten pure operations](OmegyuFFI.lean) depend
only on Lean's runtime, so loading the plugin doesn't require a native
build of the compiler proofs.

The [C bridge](lean/bridge.c) converts byte arrays and optional results.
[Curve arithmetic](main.go) and [BLS12-381 operations](bls.go) use the
pinned gnark-crypto submodule. Executions trust the external arithmetic and
the bridge. [Prague precompiles](../Omegyu/Evm/Prague/Precompile/Compute.lean)
handle gas, input formats and EVM failures in Lean.

Build the archive with `nix build .#curves`. Update the submodule,
[Go dependency](go.mod), vendor hash and [curve checks](../Tests/Curves.lean)
together. The [evaluation check](../../ci/NativeEval.lean) covers valid,
invalid and truncated points in an independent Lake project.
