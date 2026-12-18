# Deploy a Lean contract with Foundry

Use the [Lean toolchain](lean-toolchain) in this project and install
[Foundry](https://getfoundry.sh/introduction/installation/). The release
starter includes Omegyu in `vendor/omegyu`. In the repository, Lake uses
the package one directory above this project.

## Build the artifacts

Run these commands in the directory containing this file.

```sh
lake --wfail build Counter
lake env lean --run Main.lean
forge test
```

[Counter.lean](Counter.lean) defines the direct deployment. Its constructor
takes the starting count. Anyone can increment it. [Upgradeable.lean](Upgradeable.lean)
defines a separate owner-operated counter. [Main.lean](Main.lean) exports
both versions and the proxy. Edit the Lean files and repeat the first two
commands before using Forge. Forge compiles the scripts, and Lake builds
the contracts.

## Start a local chain

Start Anvil in a separate terminal. Keep it running for all the steps.

```sh
anvil --hardfork prague --host 127.0.0.1 --mnemonic-random --silent
```

In your project terminal, select the first unlocked local account.

```sh
RPC=http://127.0.0.1:8545
OWNER=$(cast rpc --rpc-url "$RPC" eth_accounts | jq -r '.[0]')
```

## Deploy the counter

Choose Cast or Forge. Both deploy a new contract. The Cast path reads
creation code from the JSON artifact. Check the constructor types first.

```sh
jq '.abi[] | select(.type == "constructor")' artifacts/Counter.json
CODE=$(jq -er .bytecode artifacts/Counter.json)
COUNTER=$(cast send --rpc-url "$RPC" --unlocked --from "$OWNER" --json \
  --create "$CODE" 'constructor(uint256)' 41 | jq -er .contractAddress)
cast call --rpc-url "$RPC" "$COUNTER" 'count()(uint256)'
```

The receipt supplies the address in `contractAddress`. The getter returns 41.

The [Forge script](script/Deploy.s.sol) uses
[`vm.getCode`](https://getfoundry.sh/reference/cheatcodes/get-code/)
and appends `abi.encode(initial)`. The [deployment helper](script/Artifacts.sol)
passes those bytes to `CREATE` and propagates constructor errors.

```sh
forge script script/Deploy.s.sol:DeployCounter --sig 'run(uint256)' 41 \
  --rpc-url "$RPC" --sender "$OWNER" --unlocked --broadcast
```

A constructor takes ABI arguments without a function selector. Use
`abi.encode` for dynamic values and tuples. A call to an initializer
includes its selector. The proxy example uses `abi.encodeCall` for that step.

## Deploy and initialize a proxy

Deploy V1 and pass the owner's address to the proxy's initializer. The
proxy constructor installs V1 and delegates `initialize(owner)` before
returning. A failed initialization reverts the proxy creation. The earlier
transaction that created V1 remains on the chain.

```sh
forge script script/Deploy.s.sol:DeployProxy --sig 'run(address)' "$OWNER" \
  --rpc-url "$RPC" --sender "$OWNER" --unlocked --broadcast
RUN=broadcast/Deploy.s.sol/31337/run-latest.json
V1=$(jq -r '.receipts[0].contractAddress' "$RUN")
PROXY=$(jq -r '.receipts[1].contractAddress' "$RUN")
cast call --rpc-url "$RPC" "$PROXY" 'owner()(address)'
cast send --rpc-url "$RPC" --unlocked --from "$OWNER" "$PROXY" 'increment()'
cast call --rpc-url "$RPC" "$PROXY" 'count()(uint256)'
```

The count is now 1. Save the chain ID, proxy and implementation addresses,
source revision, artifacts and receipts before another broadcast overwrites
`run-latest.json`. Use the implementation ABI at the proxy address.

## Upgrade an existing V1 proxy

For an existing deployment, set `PROXY` and `V1` from your records and use
the exact V1 build. The script checks the proxy runtime, ERC-1967 slot,
V1 code and owner during simulation. Each implementation embeds its own
address in the last word of the runtime template.

```sh
forge script script/Deploy.s.sol:UpgradeCounter \
  --sig 'run(address,address,uint256)' "$PROXY" "$V1" 41 \
  --rpc-url "$RPC" --sender "$OWNER" --unlocked --broadcast
cast call --rpc-url "$RPC" "$PROXY" 'count()(uint256)'
cast call --rpc-url "$RPC" "$PROXY" 'owner()(address)'
cast implementation --rpc-url "$RPC" "$PROXY"
```

The script deploys V2, then calls `upgradeToAndCall` on the proxy with
`migrateV2(41)`. The count becomes 42 and the owner stays the same. The
migration can run once. If it reverts, the proxy retains V1 and the old
count. V2 still exists at its own address.

`UUPS.Revision` checks the existing storage roots in Lean. The script's
preflight comparisons apply to the simulated state. They can't prevent a
change between simulation and inclusion. The on-chain implementation
checks the owner, active proxy, candidate UUID and migration version.
Review the proposed behavior and the code actually deployed for each upgrade.

## Use a signer on another network

Check the RPC endpoint, chain ID, signer, hardfork support and contract
addresses. The examples use Prague. Use `--unlocked` only on your private
Anvil process. For an account in a Foundry keystore, replace it with
`--account deployer` and set the sender to that account. Run the Forge
script first without `--broadcast`. Review the transaction sequence, then
repeat with `--broadcast` and check the receipts and state. A multisig
owner must submit the upgrade through its own authorization process.
