// Keep the guide, chip and artifact browser in compiler order.
export const outputs = [
  { name: 'Word IR', file: 'Counter.ir.txt', color: '#86dcff' },
  { name: 'Optimized IR', file: 'Counter.optimized.txt', color: '#72e4c7' },
  { name: 'Assembly', file: 'Counter.assembly.txt', color: '#ffd18a' },
  { name: 'Optimized assembly', file: 'Counter.assembly.optimized.txt', color: '#c7aeff' },
  { name: 'Bytecode', file: 'Counter.json', color: '#ff8951' },
  { name: 'Execution', file: 'Trace.json', color: '#80cefe' },
] as const;

export const pipeline = [
  { name: 'Lean source', file: 'Counter.lean', color: '#ff8747' },
  ...outputs,
] as const;
