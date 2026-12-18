import { stages, stopSetup, transfer, type Transfer } from './setup';
import type { Build } from './artifact';
import catalog from './generated/declarations.json';
import assets from './generated/checker.json';

export type Point = { line: number; column: number };
export type Goal = {
  name: string | null;
  hyps: { names: string[]; type: string; value?: string | null }[];
  target: string;
};
type Info = {
  hover: { pos: Point; endPos: Point; text: string } | null;
  goals: Goal[] | null;
  termGoal: Goal | null;
};
type Completion = { label: string; kind?: number; deprecated?: boolean };
type Detail = { detail: string | null; documentation: string | null };
export type Diagnostic = {
  pos?: Point;
  endPos?: Point;
  severity: 'error' | 'warning' | 'information';
  data: string;
};
export type GoalsAt = { kind: 'tactic' | 'term'; goals: Goal[]; point: Point };
export type Report = {
  completed?: { pos: Point; endPos: Point }[];
  ok: boolean;
  diagnostics: Diagnostic[];
  failure: string;
  artifact?: Build;
};
export type File = { name: string; source: string };
type Progress = (message: string) => void;

let worker: Worker | undefined;
let usage = 0;
// Only the private fallback needs a reference in the page for restarts.
// Keeping browser blobs here can pin a previous document's entire library.
const loaded = new Map<string, Uint8Array>();

// Each tab owns its compiler. Only immutable, content-addressed Lean files
// cross tabs. Keep the connections alive while this document owns the pool.
let decoders: SharedWorker[] = [];
function connect(lanes: number) {
  if (typeof SharedWorker === 'undefined') return [];
  try {
    decoders = Array.from(
      { length: lanes },
      (_, i) => new SharedWorker(assets.worker, { name: assets.pool + '-' + i }),
    );
    return decoders.map((decoder) => decoder.port);
  } catch {
    // The compiler worker can decode locally if shared workers are blocked.
    return [];
  }
}
const imports = new Set<string>();
const listeners = new Set<Progress>();
let last: File | undefined;
let tail = Promise.resolve();
let progress = '';

function notify(value: string) {
  progress = value;
  for (const listen of listeners) listen(value);
}

// Lean retains the environment for each distinct import header. Keep a
// single request in flight so queries cannot read a different info tree.
function enqueue<T>(fn: () => Promise<T>) {
  const task = tail.then(fn);
  tail = task.then(
    () => undefined,
    () => undefined,
  );
  return task;
}

function release(reason?: string) {
  stopSetup(reason);
  worker?.terminate();
  worker = undefined;
  imports.clear();
  usage = 0;
  last = undefined;
}

function request<T>(params: object, signal?: AbortSignal) {
  signal?.throwIfAborted();
  if (!globalThis.crossOriginIsolated || typeof SharedArrayBuffer === 'undefined') {
    const reason = !globalThis.crossOriginIsolated
      ? 'Lean requires cross-origin isolation. Open the site in its own tab with COOP and COEP enabled.'
      : 'Lean requires a browser that supports shared WebAssembly memory.';
    stopSetup(reason);
    throw new Error(reason);
  }
  let starting = !worker;
  const lanes = Math.min(4, Math.max(1, (navigator.hardwareConcurrency || 2) - 1));
  const ports = worker ? [] : connect(lanes);
  const init = worker ? {} : { manifest: assets, loaded, lanes, ports };
  if (!worker) {
    try {
      worker = new Worker(assets.worker);
    } catch (error) {
      stopSetup('The browser could not start the Lean worker. Reload the page to try again.');
      throw error;
    }
    transfer({ phase: 'compiler', received: 0, cached: 0 });
    notify(stages.compiler + '...');
  }
  const current = worker;
  const events = new AbortController();
  return new Promise<T>((resolve, reject) => {
    const timer = setTimeout(() => fail('Lean timed out. Try a smaller file.'), 240_000);
    const cancel = () => fail('Check canceled.');
    function done() {
      clearTimeout(timer);
      signal?.removeEventListener('abort', cancel);
      events.abort();
      notify('');
    }
    function fail(message: string) {
      done();
      release(!signal?.aborted && starting ? message : undefined);
      reject(new Error(message));
    }
    signal?.addEventListener('abort', cancel, { once: true });
    current.addEventListener(
      'error',
      () =>
        fail('Lean stopped. Retry in a desktop browser that supports shared WebAssembly memory.'),
      { signal: events.signal },
    );
    current.addEventListener(
      'message',
      ({ data }) => {
        if (data.setup) {
          const status: Transfer = data.setup;
          transfer(status);
          starting = status.phase !== 'ready';
          const message = stages[status.phase] + '...';
          if (starting && message !== progress) notify(message);
          return;
        }
        if (data.message) return notify(data.message);
        if (data.path) {
          loaded.set(data.path, data.bytes);
          return;
        }
        if (data.failure) return fail(data.failure);
        usage = data.usage;
        done();
        resolve(data.response);
      },
      { signal: events.signal },
    );
    current.postMessage({ ...init, ...params }, ports);
  });
}

// Share startup with the first check, even when both arrive in the same tick.
// The setup notice reports startup errors. A later check can retry.
export function warm() {
  void enqueue(async () => {
    if (!worker) await request({ kind: 'warm' });
  }).catch(() => {});
}

function isCurrent(file: File) {
  return last?.source === file.source && last.name === file.name;
}

async function compile(file: File, message: string, signal?: AbortSignal) {
  if (file.source.includes('\0')) throw new Error('Remove the null character from your Lean file.');
  const key = JSON.stringify(
    file.source.match(/^\s*(?:(?:public|private)\s+)?(?:module|prelude|import)\b.*$/gm) ?? [],
  );
  // A new closure can occupy over 1 GiB. Leave room below wasm32's 4 GiB
  // limit. A fresh heap reuses the compiler and mounted archives in the tab.
  if (usage > 2.5 * 2 ** 30 && !imports.has(key)) release();
  last = undefined;
  const report = await request<Report>({ kind: 'check', ...file, message }, signal);
  last = file;
  imports.add(key);
  return report;
}

// Check the exact draft first. A build then adds the encoder import and a
// separate command, so that extra imports cannot mask a missing dependency.
async function build(file: File, declaration: string, report: Report, signal: AbortSignal) {
  if (!/^[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*$/.test(declaration))
    throw new Error('Enter a declaration name such as Counter.contract.');
  const marker = crypto.randomUUID();
  const command = [
    catalog.builder,
    '#eval show IO Unit from do',
    '  let json <- IO.ofExcept (Omegyu.Site.build ' + declaration + ')',
    '  IO.println ("' + marker + '" ++ json)',
  ].join('\n');
  const source = catalog.imports + '\n' + file.source + '\n' + command + '\n';
  const result = await compile({ ...file, source }, 'Compiling for Prague...', signal);
  last = undefined;
  if (!result.ok)
    return {
      ...report,
      ok: false,
      failure:
        result.failure ||
        result.diagnostics
          .filter((d) => d.severity !== 'information')
          .map((d) => d.data)
          .join('\n'),
    };
  const output = result.diagnostics.find((d) => d.data.startsWith(marker));
  if (!output) throw new Error('Lean did not return a build result.');
  const artifact: Build = JSON.parse(output.data.slice(marker.length));
  if (
    ![artifact.artifact.bytecode, artifact.artifact.deployedBytecode].every((x) =>
      /^0x(?:[a-fA-F0-9]{2})+$/.test(x),
    ) ||
    ![artifact.creationHash, artifact.runtimeHash].every((x) => /^0x[a-fA-F0-9]{64}$/.test(x))
  )
    throw new Error('The compiler returned incomplete bytecode.');
  return { ...report, artifact };
}

export async function check(
  file: File,
  listen: Progress,
  signal: AbortSignal,
  declaration?: string,
): Promise<Report> {
  listen(progress || 'Waiting for Lean...');
  listeners.add(listen);
  try {
    return await enqueue(async () => {
      signal.throwIfAborted();
      const report = await compile(file, 'Checking the full file...', signal);
      return report.ok && declaration !== undefined
        ? build(file, declaration, report, signal)
        : report;
    });
  } finally {
    listeners.delete(listen);
  }
}

export function info(file: File, at: Point, draftCanceled?: () => boolean) {
  if (!isCurrent(file) && !draftCanceled) return;
  return enqueue(async () => {
    if (draftCanceled?.()) return;
    if (!isCurrent(file) && draftCanceled)
      await compile(file, 'Checking the draft for type information...');
    return isCurrent(file) && !draftCanceled?.()
      ? request<Info>({ kind: 'info', ...at })
      : undefined;
  });
}

let revision = 0;
export function complete(file: File, at: Point, aborted: () => boolean) {
  return enqueue(async () => {
    if (aborted()) return;
    if (!isCurrent(file)) await compile(file, 'Checking for completions...');
    if (aborted()) return;
    const id = ++revision;
    const result = await request<{ items: Completion[] }>({ kind: 'complete', ...at });
    return result.items.map((item, index) => ({
      ...item,
      describe: () =>
        enqueue(async () =>
          isCurrent(file) && id === revision
            ? request<Detail>({ kind: 'resolve', index })
            : undefined,
        ),
    }));
  });
}
