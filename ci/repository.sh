#!/usr/bin/env bash
# Check source files before generating any build products.
set -euo pipefail
timeout 60s actionlint .github/workflows/*.yml
timeout 60s shellcheck ci/*.sh
timeout 30s shellcheck -s bash nix/native.sh
timeout 30s nixfmt --check flake.nix nix/*.nix nix/native-template/flake.nix web/lean.nix
timeout 30s python3 -m compileall -q lean/scripts
timeout 30s python3 ci/docs.py
# Pin the exact upstream tree containing the public test signers. A new or
# modified file here must fail the check before the path can be excluded.
vectors=lean/testdata/ethereum/Prague
if [[ $(timeout 10s git rev-parse "HEAD:$vectors") != 1793d6ede8025cb1029b6fea4cffd86994556982 ]]; then
  echo 'Verify the changed Prague tree against the upstream archive before updating the pin.' >&2
  exit 1
fi
timeout 30s git diff --quiet HEAD -- "$vectors"
empty=$(timeout 10s git hash-object -t tree /dev/null)
timeout 30s git diff --check "$empty" HEAD -- . ":(exclude)$vectors"
# The Actions checkout has depth one. Git presents the snapshot as a root.
timeout 240s gitleaks git --no-banner --redact --ignore-gitleaks-allow \
  --log-opts="-1 --root -- . :(exclude)$vectors" .
