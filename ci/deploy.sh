#!/usr/bin/env bash
# Run the documented Cast and Forge flows on a fresh, local Prague node.
set -euo pipefail
cd "${1:-foundry}"

port=${ANVIL_PORT:-18545}
rpc=http://127.0.0.1:$port
timeout 240s anvil --host 127.0.0.1 --port "$port" --hardfork prague \
  --chain-id 31337 --mnemonic-random --silent &
node=$!
trap 'kill "$node" 2>/dev/null || true' EXIT
for _ in {1..60}; do
  kill -0 "$node"
  if timeout 2s cast chain-id --rpc-url "$rpc" >/dev/null 2>&1; then break; fi
  sleep 0.1
done
kill -0 "$node"
owner=$(timeout 10s cast rpc --rpc-url "$rpc" eth_accounts | jq -er '.[0]')
receipt=broadcast/Deploy.s.sol/31337/run-latest.json
sender=(--rpc-url "$rpc" --unlocked)

read_count() {
  timeout 10s cast call --rpc-url "$rpc" "$1" 'count()(uint256)'
}

broadcast() {
  local script=$1
  shift
  timeout 60s forge script "script/Deploy.s.sol:$script" --sig "$@" \
    --offline --use solc "${sender[@]}" --sender "$owner" --broadcast
  jq -e '.receipts | length > 0 and all(.status == "0x1")' "$receipt" >/dev/null
}

created() {
  jq -er "[.receipts[] | select(.contractAddress != null)][$1].contractAddress" "$receipt"
}

code=$(jq -er .bytecode artifacts/Counter.json)
manual=$(timeout 20s cast send "${sender[@]}" --from "$owner" --json \
  --create "$code" 'constructor(uint256)' 41 | jq -er '.contractAddress')
test "$(read_count "$manual")" = 41
broadcast DeployCounter 'run(uint256)' 17
test "$(read_count "$(created 0)")" = 17

broadcast DeployProxy 'run(address)' "$owner"
v1=$(created 0)
proxy=$(created 1)
test "$(read_count "$proxy")" = 0
timeout 20s cast send "${sender[@]}" --from "$owner" "$proxy" 'increment()' --json |
  jq -e '.status == "0x1"' >/dev/null

broadcast UpgradeCounter 'run(address,address,uint256)' "$proxy" "$v1" 41
test "$(read_count "$proxy")" = 42
actual=$(timeout 10s cast call --rpc-url "$rpc" "$proxy" 'owner()(address)')
test "${actual,,}" = "${owner,,}"
echo "Cast, Forge, proxy initialization and upgrade passed."
