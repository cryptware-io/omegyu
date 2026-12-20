import { startPages } from './start';
import { Types, Storage, Composition, Calls, Proofs } from './contracts';
import { Solidity, Benchmarks } from './solidity';
import { CounterWalkthrough, Mappings, SumTypes } from './solidity-start';
import { Modifiers, ContractLaws, GasBudgets } from './solidity-checks';
import { Compiler, Artifacts, Lifetime, Execution } from './verification';
import { Recipes, Library } from './library';
import { Groth16 } from './groth16';
import { Resources } from './resources';
import { LinkedContracts } from './linked-contracts';
import { Deployment } from './deployment';
import type { chapters } from './routes';
import type { topic } from './topic';

export const pages = {
  ...startPages,
  'data-types': Types,
  'from-solidity': CounterWalkthrough,
  mappings: Mappings,
  'sum-types': SumTypes,
  modifiers: Modifiers,
  solidity: Solidity,
  'contract-laws': ContractLaws,
  'gas-budgets': GasBudgets,
  benchmarks: Benchmarks,
  deployment: Deployment,
  storage: Storage,
  composition: Composition,
  calls: Calls,
  quorum: Recipes,
  library: Library,
  groth16: Groth16,
  proofs: Proofs,
  compiler: Compiler,
  lifetime: Lifetime,
  resources: Resources,
  'linked-contracts': LinkedContracts,
  execution: Execution,
  artifacts: Artifacts,
} satisfies Record<(typeof chapters)[number]['slug'], ReturnType<typeof topic>[]>;
