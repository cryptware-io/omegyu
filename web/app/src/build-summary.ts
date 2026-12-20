import type { Build } from './artifact';

// Each byte takes two hex digits after the 0x prefix.
export function buildSummary({ artifact }: Build) {
  return {
    name: artifact.contractName,
    runtime: (artifact.deployedBytecode.length - 2) / 2,
    creation: (artifact.bytecode.length - 2) / 2,
  };
}
