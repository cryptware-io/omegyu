export const NOT_FOUND = '/404';
export const chapters = [
  {
    slug: '',
    keywords: 'EVM smart contracts, Lean 4, formal verification',
    group: 'Get started',
    title: 'Introduction',
    summary:
      'Write an EVM contract in Lean, prove a property of its code, and inspect the compiled bytecode.',
  },
  {
    slug: 'first-contract',
    keywords: 'counter contract, Lean DSL, transaction',
    group: 'Get started',
    title: 'Your first contract',
    summary:
      'Build a counter and send a transaction. Then change the getter to see why its proof fails.',
  },
  {
    slug: 'data-types',
    keywords: 'EVM types, expressions, ABI encoding',
    group: 'Get started',
    title: 'Types and expressions',
    summary:
      'Read a function signature, name an expression, and run a storage read. Then choose which values to pass, store, or return.',
  },
  {
    slug: 'from-solidity',
    keywords: 'Solidity to Lean, contract interface, handlers',
    group: 'For Solidity developers',
    title: 'Read a counter',
    summary:
      'Start with two Solidity functions. Follow the same calls through a Lean interface, a storage field, and two handlers.',
  },
  {
    slug: 'mappings',
    keywords: 'storage mapping, delegation, deadlines',
    group: 'For Solidity developers',
    title: 'State and mappings',
    summary:
      'Give Bob permission until a deadline. Choose the storage keys, write an expiry, and check the exact second it stops working.',
  },
  {
    slug: 'sum-types',
    keywords: 'inductive types, enums, pattern matching',
    group: 'For Solidity developers',
    title: 'Enums with data',
    summary:
      'A vote can belong to a signer or a committee. Give each case its own fields so the code cannot mix them up.',
  },
  {
    slug: 'modifiers',
    keywords: 'reentrancy lock, restricted calls, ERC-20',
    group: 'For Solidity developers',
    title: 'Modifiers and calls',
    summary:
      'Protect two entry points with one lock. Follow a payment into an ERC-20 contract and see which calls the escrow can make.',
  },
  {
    slug: 'solidity',
    keywords: 'ERC-20 escrow, token transfers, settlement',
    group: 'For Solidity developers',
    title: 'ERC-20 escrow',
    summary:
      'Approve a payment, release the tokens to the seller, and test who gets paid at the deadline.',
  },
  {
    slug: 'contract-laws',
    keywords: 'contract invariants, handler proofs, property testing',
    group: 'For Solidity developers',
    title: 'From tests to proofs',
    summary:
      'A getter passes two assertions. What about every other stored value? State the rule once and check it against the installed handler.',
  },
  {
    slug: 'gas-budgets',
    keywords: 'gas certification, execution gas, gas limits',
    group: 'For Solidity developers',
    title: 'Set a gas budget',
    summary:
      'Compare the first two increments, then lower the execution budget by one gas and check the result in Lean.',
  },
  {
    slug: 'benchmarks',
    keywords: 'Solidity benchmarks, deployment gas, bytecode size',
    group: 'For Solidity developers',
    title: 'Size and gas',
    summary:
      'Compare bytecode size and transaction costs for four contracts. Each pair runs on a fresh Prague EVM.',
  },
  {
    slug: 'deployment',
    keywords: 'Foundry, Forge, Cast, upgradeable proxy',
    group: 'For Solidity developers',
    title: 'Deploy with Foundry',
    summary:
      'Build a Lean package, deploy a counter with Cast or Forge, then upgrade a proxy without losing its state.',
  },
  {
    slug: 'storage',
    keywords: 'storage layout, slot packing, transient storage',
    group: 'Contracts',
    title: 'Storage and packing',
    summary: 'Place fields in a slot and reuse one packed record across two storage regions.',
  },
  {
    slug: 'composition',
    keywords: 'access manager, authorization, restricted methods',
    group: 'Contracts',
    title: 'Access control',
    summary: 'Use an access manager to protect a setter while keeping the getter public.',
  },
  {
    slug: 'calls',
    keywords: 'call permissions, gas stipend, external contracts',
    group: 'Contracts',
    title: 'External calls',
    summary: 'Limit which contracts a method can call and how much gas it can forward.',
  },
  {
    slug: 'quorum',
    keywords: 'recursive types, weighted voting, ERC-1271',
    group: 'Contracts',
    title: 'Recursive policies',
    summary:
      'Store an ERC-1271 approval policy with nested councils, then count weighted votes with a fold.',
  },
  {
    slug: 'library',
    keywords: 'Merkle trees, inclusion proofs, airdrop',
    group: 'Contracts',
    title: 'Merkle proofs',
    summary: 'Generate proofs for four tree types and verify a token allocation in an airdrop.',
  },
  {
    slug: 'groth16',
    keywords: 'Groth16 verifier, BLS12-381, zero-knowledge proofs',
    group: 'Contracts',
    title: 'Groth16 on BLS12-381',
    summary:
      'Deploy a verifier with an immutable key. Check a published proof, then change a public input to see why the same proof fails.',
  },
  {
    slug: 'proofs',
    keywords: 'handler verification, dispatch, Lean theorem',
    group: 'Verification',
    title: 'Prove a handler law',
    summary:
      'Specify what a method must do when it succeeds. Check that the contract routes the call to the handler you verified.',
  },
  {
    slug: 'compiler',
    keywords:
      'verified compiler, semantic preservation, IR, assembly optimization, peephole rules, EVM bytecode',
    group: 'Verification',
    title: 'Compiler guarantees',
    summary:
      'Check when a proof about your Lean code applies to the bytecode that the EVM executes.',
  },
  {
    slug: 'lifetime',
    keywords: 'contract deployment, transaction history, state invariants',
    group: 'Verification',
    title: 'Deployment and calls',
    summary:
      'Check which code runs at an address and how each call changes the state of the deployed contract.',
  },
  {
    slug: 'resources',
    keywords: 'symbolic gas, memory bounds, stack depth',
    group: 'Verification',
    title: 'Gas, memory, and stack',
    summary:
      'Set resource limits, inspect execution peaks, and find a certified bound for each input size.',
  },
  {
    slug: 'linked-contracts',
    keywords: 'linked contracts, gas composition, certified dependencies',
    group: 'Verification',
    title: 'Gas across contracts',
    summary:
      'Combine gas certificates for linked contracts. Set a limit for each vault method that calls an ERC-20 token.',
  },
  {
    slug: 'execution',
    keywords: 'Prague EVM, Pectra, Ethereum execution tests',
    group: 'Verification',
    title: 'Pectra execution',
    summary:
      "Step through a transaction on Omegyu's EVM. See what Lean proves and how to run Ethereum's execution tests.",
  },
  {
    slug: 'artifacts',
    keywords: 'ABI, creation code, runtime bytecode',
    group: 'Reference',
    title: 'Bytecode and ABI',
    summary: 'Inspect the counter build and deploy its bytecode on a local chain.',
  },
] as const;
export const chapterPath = (slug: string) => '/docs/' + (slug ? slug + '/' : '');
export const examples = [
  {
    id: 'Withdraw',
    title: 'Balance conservation',
    label: 'Withdrawal amount',
    value: 35,
    description: 'Withdraw up to 100 units. Try 101 to see how the model rejects an overdraft.',
  },
  {
    id: 'Access',
    title: 'Owner-only update',
    label: 'Caller ID',
    value: 7,
    description: 'Owner 7 can change the stored value from 10 to 50. Try a different caller.',
  },
  {
    id: 'Bitmap',
    title: 'Bitmap position',
    label: 'Bit index',
    value: 513,
    description:
      'Find a flag inside a sequence of 256-bit words. Index 256 starts the second word.',
  },
  {
    id: 'Message',
    title: 'Settlement cap',
    label: 'Requested units',
    value: 150,
    description:
      'Settle at most the 100 locked units. The proof covers every amount and lock size.',
  },
] as const;
export const contracts = [
  {
    id: 'Counter',
    title: 'Counter',
    guide: 'first-contract',
    description:
      'Send an increment transaction, then read count. Deploy another counter to start again at zero.',
  },
  {
    id: 'Escrow',
    title: 'Token escrow',
    guide: 'solidity',
    description:
      'Deploy Token first. Select it here, choose Bob as the seller, and set the expiry to 100. Approve the escrow on Token before funding it.',
  },
  {
    id: 'TokenReader',
    title: 'ERC-20 balance and allowance reader',
    guide: 'calls',
    description:
      'Choose a default token at deployment. Read two balances or check how much a spender can draw from a token.',
  },
  {
    id: 'TokenReaderLaws',
    title: 'Token reader proofs',
    guide: 'calls',
    description: 'Check which token can affect each result and how the reader uses its answers.',
  },
  {
    id: 'Delegation',
    title: 'Scoped delegation',
    guide: 'data-types',
    description: 'Grant a time-limited permission, then advance the block time and check it again.',
  },
  {
    id: 'EscrowLaws',
    title: 'Escrow settlement proofs',
    guide: 'solidity',
    description: 'Check who receives the locked tokens before and after the deadline.',
  },
  {
    id: 'DelegationLaws',
    title: 'Delegation proofs',
    guide: 'data-types',
    description: 'Check whose grants can change and when they expire.',
  },
  {
    id: 'Lending',
    title: 'Kinked rate lending',
    guide: 'composition',
    description:
      'See how the borrowing rate changes as borrowers use more of the market liquidity.',
  },
  {
    id: 'AMM',
    title: 'Liquidity pool',
    guide: 'composition',
    description: 'Compare how the pricing curves value a swap between the two assets.',
  },
  {
    id: 'ManagedLimit',
    title: 'Managed limit',
    guide: 'composition',
    description: 'Check who can change a managed limit.',
  },
  {
    id: 'Requests',
    title: 'Limit requests',
    guide: 'composition',
    description: 'Compare a public request with a managed update.',
  },
  {
    id: 'DoubleHash',
    title: 'Double SHA-256',
    guide: 'resources',
    description: 'Enter a message as hex bytes. The contract hashes it twice with SHA-256.',
  },
  {
    id: 'Wrapped',
    title: 'Wrapped ether',
    guide: 'calls',
    description: 'Withdraw ether with a limit of 20,000 gas on the payment.',
  },
  {
    id: 'Vault',
    title: 'ERC-4626 vault',
    guide: 'composition',
    description:
      'Compare the number of shares you get for a deposit with the assets you can redeem.',
  },
  {
    id: 'Token',
    title: 'ERC-20 token',
    guide: 'composition',
    description: 'Set the initial supply, deploy the token, and check the balance of the deployer.',
  },
  {
    id: 'ManagedToken',
    title: 'Managed token',
    guide: 'composition',
    description: 'Compare the mint and burn permissions with the fixed-supply token.',
  },
  {
    id: 'Release',
    title: 'Release approval',
    guide: 'composition',
    description: 'Check who can authorize an upgrade.',
  },
  {
    id: 'Upgradeable',
    title: 'Upgradeable counter',
    guide: 'composition',
    description: 'Compare the two counter implementations.',
  },
  {
    id: 'Many',
    title: 'Multiple input lengths',
    guide: 'resources',
    description:
      'Set separate limits on the lengths of two byte strings and the number of loop iterations.',
  },
  {
    id: 'ExplicitLayout',
    title: 'Explicit storage layout',
    guide: 'storage',
    description: 'Set the offset of total to 32. Lean rejects the overlap with count.',
  },
  {
    id: 'Openings',
    title: 'Build four Merkle proofs',
    guide: 'library',
    description:
      'Build the trees and verify the generated paths. Change the amount in the entitlement to see the guard fail.',
  },
  {
    id: 'Airdrop',
    title: 'Merkle airdrop',
    guide: 'library',
    description:
      'Check how a claim proves the recipient and amount, then marks the allocation as paid.',
  },
  {
    id: 'Quorum',
    title: 'Recursive approval policy',
    guide: 'quorum',
    description:
      'Approval requires Alice and at least two of Bob, Carol, and Dave. Call approveHash from each signer with the same digest.',
  },
  {
    id: 'Verifier',
    title: 'Groth16 verifier',
    guide: 'groth16',
    description:
      'Deploy with the sample key. Read verifyProof for [15, 5], then change 15 to 999 and read again.',
  },
  {
    id: 'VerifierLaws',
    title: 'Groth16 verification proof',
    guide: 'groth16',
    description: 'Check which assumptions about curve operations the verifier proof needs.',
  },
  {
    id: 'VerifierVectors',
    title: 'Groth16 test vectors',
    guide: 'groth16',
    description:
      'Check the pairing comparisons for a valid proof, a changed signal, and a changed proof.',
  },
  {
    id: 'QuorumLaws',
    title: 'Council ballot proofs',
    guide: 'quorum',
    description:
      'Check all 16 ways the four members can vote. The theorem imports the published Quorum contract.',
  },
  {
    id: 'ClaimLaws',
    title: 'Airdrop settlement proofs',
    guide: 'library',
    description:
      'Check the claim laws against the published Airdrop implementation. Change the settlement claim to see which proof fails.',
  },
  {
    id: 'LimitLaws',
    title: 'Managed limit proofs',
    guide: 'proofs',
    description:
      'Check the authorization and update laws against the published ManagedLimit implementation.',
  },
] as const;
export const exercises = [...contracts, ...examples];
export const playgroundPath = (id: string) => '/playground/?example=' + encodeURIComponent(id);
