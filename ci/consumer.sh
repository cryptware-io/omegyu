#!/usr/bin/env bash
# Run the Lake walkthrough with the local package in place of the release tag.
set -euo pipefail
root=$PWD
tmp=$(timeout 5s mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
timeout 30s lake new counter lib
cd counter
printf '\n[[require]]\nname = "omegyu"\npath = "%s"\n' "$root" >>lakefile.toml
timeout 30s lake update omegyu
timeout 5s cp "$root/foundry/Counter.lean" .
timeout 5s awk -f - "$root/docs/getting-started.md" >Main.lean <<'AWK'
/^```lean$/ { code=1; next }
/^```$/ { code=0 }
code
AWK
timeout 600s lake --wfail build Counter +Omegyu.Compile.Export
timeout 120s lake env lean -DwarningAsError=true --run Main.lean
timeout 10s jq -e '
  [.abi[] | select(.type == "constructor") | .inputs[].type] == ["uint256"]
  and (.bytecode | startswith("0x") and length > 2)
' artifacts/Counter.json
