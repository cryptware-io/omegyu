import type { Build, Entry } from '../artifact';

export type Artifact = Build['artifact'];
export const users = [
  { name: 'Alice', address: '0x1000000000000000000000000000000000000001' },
  { name: 'Bob', address: '0x2000000000000000000000000000000000000002' },
  { name: 'Carol', address: '0x3000000000000000000000000000000000000003' },
  { name: 'Dave', address: '0x4000000000000000000000000000000000000004' },
] as const;
export const actions = (abi: Entry[]) =>
  abi.filter((e) => ['function', 'receive', 'fallback'].includes(e.type));
export const readOnly = (e: Entry) => e.stateMutability === 'view' || e.stateMutability === 'pure';
export type Call = {
  target: { create: Artifact } | { address: string; index: number };
  sender: string;
  inputs: string[];
  value: string;
  timestamp: string;
};
export type Receipt = {
  creation: boolean;
  sender: string;
  status: 'success' | 'halt' | 'revert' | 'validation-error';
  text: string;
  output: string;
  gas: bigint;
  spent: bigint;
  data: string;
  address: string;
  logs: string[];
  time: string;
  next: string;
};
export type Response = { receipt: Receipt } | { error: string } | { failure: string };
