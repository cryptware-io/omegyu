#!/usr/bin/env bash
# Test the exact archives in an isolated downstream project without Git or a network.
set -euo pipefail
release=$(realpath "${1:?pass the output of nix build .#release}")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LAKE_NO_CACHE=1

# The starter must ship the same source tree as the standalone package.
mkdir "$tmp/pkg" "$tmp/counter"
tar -xzf "$release"/omegyu-*-src.tar.gz -C "$tmp/pkg"
tar -xzf "$release"/omegyu-*-foundry.tar.gz -C "$tmp/counter"
diff -qr "$tmp/pkg" "$tmp/counter/vendor/omegyu"
test ! -e "$tmp/pkg/lean/Tests"
test ! -e "$tmp/pkg/lean/testdata"
test ! -e "$tmp/pkg/.lake"
test ! -e "$tmp/counter/.lake"
test -s "$tmp/pkg/lean/OmegyuNative.lean"
test -s "$tmp/pkg/lean/native/OmegyuFFI.lean"
test ! -e "$tmp/pkg/lean/native/gnark-crypto"
test -z "$(find "$tmp/counter" -type l -print -quit)"
cd "$tmp/counter"
cache=("$release"/omegyu-*-*-*.tar.gz)
test "${#cache[@]}" = 1
lake -d vendor/omegyu unpack "${cache[0]}"
for notice in LICENSE COPYRIGHT; do
  cmp "$tmp/pkg/$notice" "$notice"
  cmp "$tmp/pkg/$notice" "vendor/omegyu/.lake/build/$notice"
done
lake -d vendor/omegyu --no-build --wfail build Omegyu
lake --wfail build Counter
lake env lean -DwarningAsError=true --run Main.lean
test -s artifacts/ERC1967Proxy.json
test -s artifacts/CounterV1.json
test -s artifacts/CounterV2.json
test -s artifacts/Counter.json
