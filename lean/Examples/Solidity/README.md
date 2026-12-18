# Compare the same contracts on Prague

Use the pinned toolchain at the repository root.

```sh
nix develop
just docs-install
just artifacts
just compare
```

`just compare` consumes the JSON files in `lean/artifacts/`. Pass the
same directory to both artifact and comparison commands to use another
location. The website repeats the comparison with its own published builds.

The [driver](../../../web/app/scripts/content/benchmark.ts) checks the public
ABI, including outputs, mutability, errors and indexed events. It executes
each pair in fresh instances of [revm-wasm](https://github.com/wighawag/revm-wasm).
It compares the calls, return and revert data, status, addresses and logs.
[Compare.lean](../../scripts/Compare.lean) replays the Omegyu transactions
in the Lean VM and checks gas, output bytes, status and target addresses.
This exercises 75 transactions. It does not establish general equivalence.

Solidity 0.8.33 uses the IR pipeline, 200 optimizer runs, Prague and no
CBOR trailer. The table reports a local run with revm 42.0.1. Init bytes
exclude constructor arguments. Installed bytes include the constructor's
immutable values. Receipt gas includes the intrinsic charge, external
work and refunds. Each call starts a new transaction with cold slots.

| Contract | Compiler | Init bytes | Installed bytes | Deployment gas | First call | Repeat |
|---|---|---:|---:|---:|---:|---:|
| [Escrow](../Assets/Escrow.lean) | Omegyu | 762 | 782 | 222,589 | 82,217 | 48,017 |
| [Escrow](Escrow.sol) | Solidity | 1,700 | 1,351 | 347,487 | 82,747 | 48,547 |
| [Delegation](../Access/Delegation.lean) | Omegyu | 283 | 263 | 110,195 | 46,053 | 28,953 |
| [Delegation](Delegation.sol) | Solidity | 334 | 308 | 119,927 | 46,198 | 29,098 |
| [Airdrop](../Assets/Airdrop.lean) | Omegyu | 1,210 | 1,200 | 313,542 | 80,231 | 41,231 |
| [Airdrop](Airdrop.sol) | Solidity | 1,194 | 1,012 | 274,159 | 80,395 | 41,404 |
| [Vault](../../Omegyu/Std/ERC/Vault.lean) | Omegyu | 4,338 | 4,276 | 981,300 | 130,439 | 62,039 |
| [Vault](Vault.sol) | Solidity | 4,093 | 3,765 | 874,198 | 131,273 | 62,873 |

- Escrow funds the same agreement with 100 units twice. The test then
  exercises release and the refund boundary.
- Delegation updates one permission from expiry 5 to 9.
- Airdrop claims index 0 then 1 for the same account, with a one-sibling
  proof each. Both claims touch one bitmap word. The second empties the
  distributor's balance and earns a storage refund.
- Vault deposits 100 units twice for one owner. Further transactions
  exercise donations, share allowances and the rounding of each preview.

Both implementations use the same compiled Omegyu token. Each payment
assumes an exact transfer and an ABI boolean. The Solidity vault uses
OpenZeppelin Math 5.6.1 for full-precision products and division. Gas
depends on these inputs, including slot history and token behavior.
