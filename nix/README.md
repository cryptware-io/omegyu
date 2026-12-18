# Build with Nix

Use Nix 2.27 or later with flakes and `nix-command`. Initialize the
[gnark-crypto submodule](../lean/native/README.md) before running Nix
from a Git checkout. Nix loads the submodule before selecting a shell,
including `docs`. Run commands from the repository root.

| Command | Result |
| --- | --- |
| `nix develop .#library` | Pinned Lean and Lake for downstream work |
| `nix develop .#native` | [Native consumer shell](../lean/native/README.md) and a source link in `.lake/omegyu-src` |
| `nix develop` | Lean, native curves, Foundry, solc and maintenance tools |
| `nix develop .#ci` | Lean and checks without compiling Foundry |
| `nix develop .#docs` | Site tools and the browser compiler |
| `nix build` | Public Lake package, sources and compiled Lean modules |
| `nix build .#starter` | Source project with a local Omegyu dependency |
| `nix build .#release` | Source and starter archives plus the Lake cache for this platform |
| `nix build .#curves` | Native static archive for the [curve provider](../lean/native/README.md) |
| `nix build .#checks.x86_64-linux.native` | Run the [consumer](native-template/Main.lean) and check `#eval` in an isolated Linux build |

The flake defines Lean packages for x86-64 Linux, Arm64 Linux, and Apple
silicon. CI checks the native consumer and Lake archive on each platform.
Site CI runs on x86-64 Linux. The [browser toolchain](../web/lean.nix)
uses a separate 32-bit module format.

## Inspect the distribution

[package.nix](package.nix) selects the public sources, license, copyright
notice, manifest and toolchain. It builds the library without a network cache.
[starter.nix](starter.nix) resolves the shared upgrade example and pins a
path dependency on the packaged sources. [release.nix](release.nix) uses
`lake pack` for the platform archive. It packs a clean build so local
binaries and unrelated test outputs stay out of the release. All three
archives include the [license](../LICENSE) and [copyright notice](../COPYRIGHT).

```sh
nix build .#release
nix develop .#library -c ci/check-release.sh result
```

The check unpacks the assets, compares the two copies of the library and
requires Lake to reuse the compiled modules. It then builds a consumer
and emits all four artifacts. Use a writable directory for development.
To work on the starter without a Git checkout of your own, extract the
`*-foundry.tar.gz` archive.

## Update the toolchain

Change [lean-toolchain](../lean-toolchain), the
[template pin](native-template/lean-toolchain) and each platform hash in
[flake.nix](../flake.nix) together. Update manifests with
`lake -d lean/native update`, `lake update`, `lake -d lean update` and
`lake -d foundry update`. Check the browser import closure separately.
Keep a change to the native dependency and its vendor hash in one commit.
