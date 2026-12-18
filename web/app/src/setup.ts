import { useSyncExternalStore } from 'react';

export const stages = {
  idle: '',
  compiler: 'Loading the Lean compiler',
  starting: 'Starting Lean',
  library: 'Loading Lean and Omegyu',
  initializing: 'Initializing Lean',
  ready: 'Lean is ready',
  failed: 'Lean could not start',
};
export type Transfer = {
  phase: keyof typeof stages;
  received: number;
  cached: number;
  // Unknown only until the worker has checked the cache directory.
  downloadBytes?: number;
};
type Hints = 'none' | 'loading' | 'ready' | 'failed';
type Status = Transfer & { hints: Hints; failure: string };
const initial: Status = { phase: 'idle', received: 0, cached: 0, hints: 'none', failure: '' };
let current = initial;
const listeners = new Set<() => void>();
function update(status: Status) {
  current = status;
  for (const listen of listeners) listen();
}
function subscribe(listen: () => void) {
  listeners.add(listen);
  return () => listeners.delete(listen);
}
export function useSetup() {
  return useSyncExternalStore(
    subscribe,
    () => current,
    () => initial,
  );
}
export function transfer(status: Transfer) {
  update({ ...status, hints: current.hints, failure: '' });
}
export function stopSetup(failure = '') {
  update({ ...initial, hints: current.hints, phase: failure ? 'failed' : 'idle', failure });
}

// Only report the files in mounted editors. A late response from a previous
// page cannot change the readiness of the current page.
const files = new Map<symbol, Hints>();
function refresh() {
  const states = new Set(files.values());
  const hints = states.has('loading')
    ? 'loading'
    : states.has('failed')
      ? 'failed'
      : states.size
        ? 'ready'
        : 'none';
  if (hints !== current.hints) update({ ...current, hints });
}
export function watchHints(rows: Promise<unknown[]>) {
  const id = Symbol();
  files.set(id, 'loading');
  refresh();
  void rows.then((data) => {
    if (!files.has(id)) return;
    files.set(id, data.length ? 'ready' : 'failed');
    refresh();
  });
  return () => {
    files.delete(id);
    refresh();
  };
}
