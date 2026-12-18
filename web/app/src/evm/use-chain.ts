import { useCallback, useEffect, useRef, useState } from 'react';
import { users, type Call, type Response, type Artifact } from './model';

type Origin = { draft: boolean; creationHash: string | undefined };
export type Instance = Origin & { address: string; image: Artifact };

export function useChain() {
  const worker = useRef<Worker | undefined>(undefined);
  const timer = useRef<number | undefined>(undefined);
  const [busy, wait] = useState(false);
  const [failure, fail] = useState('');
  const [instances, setInstances] = useState<Instance[]>([]);
  const [sender, setSender] = useState<string>(users[0].address);
  const [time, setTime] = useState('1');

  const stop = useCallback(() => {
    clearTimeout(timer.current);
    worker.current?.terminate();
    worker.current = undefined;
  }, []);
  useEffect(() => stop, [stop]);
  function clear() {
    stop();
    wait(false);
    setInstances([]);
    setTime('1');
    setSender(users[0].address);
    fail('');
  }
  function submit(request: Call, origin: Origin, done: (reply: Response) => void) {
    if (busy || failure) return;
    wait(true);
    function broken(reason: string) {
      stop();
      fail(reason + ' Clear the chain to start a new session.');
      wait(false);
    }
    try {
      const w = (worker.current ??= new Worker(new URL('./worker.ts', import.meta.url), {
        type: 'module',
      }));
      timer.current = window.setTimeout(() => broken('The local EVM timed out.'), 45000);
      const controller = new AbortController();
      const { signal } = controller;
      w.addEventListener('error', (e) => broken(e.message || 'Could not load the local EVM.'), {
        signal,
      });
      w.addEventListener('messageerror', () => broken('The EVM returned an unreadable result.'), {
        signal,
      });
      w.addEventListener(
        'message',
        ({ data }: MessageEvent<Response>) => {
          controller.abort();
          if (worker.current !== w) return;
          clearTimeout(timer.current);
          if ('failure' in data) return broken(data.failure);
          if ('receipt' in data) {
            const { address, status, next } = data.receipt;
            setTime(next);
            const target = request.target;
            if ('create' in target && status === 'success')
              setInstances((all) => [...all, { address, image: target.create, ...origin }]);
          }
          wait(false);
          done(data);
        },
        { signal },
      );
      w.postMessage(request, []);
    } catch {
      broken('Could not start the local EVM.');
    }
  }
  return { busy, failure, submit, clear, instances, sender, setSender, time };
}
