export const NOT_FOUND = '/404';
export const chapters = [
  {
    slug: '',
    keywords: 'EVM smart contracts, Lean 4, formal verification',
    group: 'Get started',
    title: 'Introduction',
    summary:
      'Write EVM contracts in Lean and prove properties of their public functions before deployment.',
  },
  {
    slug: 'first-contract',
    keywords: 'counter contract, Lean DSL, transaction',
    group: 'Get started',
    title: 'Your first contract',
    summary:
      'Deploy a counter in the browser and prove that its getter returns the stored value for any caller.',
  },
  {
    slug: 'data-types',
    keywords: 'EVM types, expressions, ABI encoding',
    group: 'Get started',
    title: 'Types and expressions',
    summary:
      'Map Solidity types to Lean, declare function signatures, and distinguish pure expressions from storage operations.',
  },
  {
    slug: 'from-solidity',
    keywords: 'Solidity to Lean, contract interface, handlers',
    group: 'For Solidity developers',
    title: 'Read a counter',
    summary:
      'Compare the function signatures, storage layouts, and overflow checks of a Solidity counter and its Lean implementation.',
  },
  {
    slug: 'mappings',
    keywords: 'storage mapping, delegation, deadlines',
    group: 'For Solidity developers',
    title: 'State and mappings',
    summary:
      'Store permissions in a nested mapping and enforce the expiry timestamp for each grant.',
  },
  {
    slug: 'sum-types',
    keywords: 'inductive types, enums, pattern matching',
    group: 'For Solidity developers',
    title: 'Enums with data',
    summary:
      'Use a Lean inductive type to represent a voting seat held by a signer or a committee. Each case has its own fields.',
  },
  {
    slug: 'modifiers',
    keywords: 'reentrancy lock, restricted calls, ERC-20',
    group: 'For Solidity developers',
    title: 'Modifiers and calls',
    summary:
      'Apply a shared reentrancy lock to the escrow and restrict its external calls to two ERC-20 functions.',
  },
  {
    slug: 'solidity',
    keywords: 'ERC-20 escrow, token transfers, settlement',
    group: 'For Solidity developers',
    title: 'ERC-20 escrow',
    summary:
      'Implement an ERC-20 escrow and prove who can release the funds and who receives them at expiry.',
  },
  {
    slug: 'contract-laws',
    keywords: 'contract invariants, handler proofs, property testing',
    group: 'For Solidity developers',
    title: 'From tests to proofs',
    summary:
      'Prove that count() returns the stored value and leaves storage unchanged for every caller and initial state.',
  },
  {
    slug: 'gas-budgets',
    keywords: 'gas certification, execution gas, gas limits',
    group: 'For Solidity developers',
    title: 'Set a gas budget',
    summary:
      'Set an execution gas limit for increment() and check it against the compiled bytecode. Transaction receipts also include intrinsic gas.',
  },
  {
    slug: 'benchmarks',
    keywords: 'Solidity benchmarks, deployment gas, bytecode size',
    group: 'For Solidity developers',
    title: 'Size and gas',
    summary:
      'Compare runtime bytecode size and transaction costs for four contracts compiled from Solidity and Lean on a fresh Prague EVM.',
  },
  {
    slug: 'deployment',
    keywords: 'Foundry, Forge, Cast, upgradeable proxy',
    group: 'For Solidity developers',
    title: 'Deploy with Foundry',
    summary:
      'Deploy an Omegyu artifact with Cast or Forge and upgrade a proxy while preserving its storage.',
  },
  {
    slug: 'storage',
    keywords: 'storage layout, slot packing, transient storage',
    group: 'Contracts',
    title: 'Storage and packing',
    summary:
      'Pack fields into 256-bit slots and reuse the layout in persistent and transient storage.',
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
    summary:
      'Restrict external calls by target address and function selector, and cap the gas each call forwards.',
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
      'Deploy a Groth16 verifier with an immutable key and check a proof against valid and modified public inputs.',
  },
  {
    slug: 'proofs',
    keywords: 'handler verification, dispatch, Lean theorem',
    group: 'Verification',
    title: 'Prove a handler law',
    summary:
      'Verify the dispatch table and prove postconditions for a public getter and an access-controlled setter.',
  },
  {
    slug: 'compiler',
    keywords:
      'verified compiler, semantic preservation, IR, assembly optimization, peephole rules, EVM bytecode',
    group: 'Verification',
    title: 'Compiler guarantees',
    summary:
      'The compiler proofs relate return data, state changes, and reverts in the Lean source to execution of the compiled bytecode.',
  },
  {
    slug: 'lifetime',
    keywords: 'contract deployment, transaction history, state invariants',
    group: 'Verification',
    title: 'Deployment and calls',
    summary:
      'Prove that a storage invariant holds after deployment and survives a sequence of transactions.',
  },
  {
    slug: 'resources',
    keywords: 'symbolic gas, memory bounds, stack depth',
    group: 'Verification',
    title: 'Gas, memory, and stack',
    summary:
      'Certify bounds on execution gas, memory use, and stack height for fixed and variable input sizes.',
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
      "Inspect a Prague transaction trace, review the execution proof, and run Ethereum's official execution tests.",
  },
  {
    slug: 'artifacts',
    keywords: 'ABI, creation code, runtime bytecode',
    group: 'Reference',
    title: 'Bytecode and ABI',
    summary:
      'Inspect the ABI, creation code, and runtime bytecode in an Omegyu artifact and deploy it locally.',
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
