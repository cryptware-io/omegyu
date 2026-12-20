# Contract standard library

Choose the smallest component that provides the behavior you need.
Import its law module when writing proofs. Register reusable components
in [Omegyu.lean](../../Omegyu.lean).

| Area | Scope |
| --- | --- |
| [ERC](ERC) | [Interface signatures](ERC/Interfaces), ERC-20, vaults, ERC-1967 proxies and UUPS upgrades |
| [Security](Security) | Access management, capabilities, initializers, locks, callbacks and call restrictions |
| [Storage](Storage/README.md) | Packed persistent and transient storage |
| [Immutable](Immutable.lean) | Constructor data installed in runtime code |
| [History](History.lean) | Access to historical block hashes |
| [Crypto](Crypto) | Merkle trees, Groth16 verification and precompile calls |
| [Finance](Finance/README.md) | Shares, interest, lending, swaps and settlement |
| [Math](Math.lean) and [Data](Data) | Arithmetic and shared data structures |

See [Token's payment guarantees](ERC/Token/Provider.lean) and
[Vault's backing proof](ERC/Vault/Law/Protocol.lean) for a property
that spans two installations.

For a composable component, separate its storage reservations, handler
implementations and installed surface. Specify who can initialize or
change it and what must hold across callbacks. See
[the UUPS authorization example](ERC/UUPS/Custom.lean) and
[the upgrade walkthrough](../../../foundry/README.md).
