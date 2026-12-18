import wasm from 'revm-wasm/revm.wasm?url';
import { openChain } from './chain';
import { session } from './engine';
import { users, type Call, type Response } from './model';

const execute = openChain(
  wasm,
  users.map((u) => u.address),
).then(session);
self.addEventListener('message', async ({ data }: MessageEvent<Call>) => {
  let response: Response;
  try {
    response = (await execute)(data);
  } catch (e) {
    response = { failure: e instanceof Error ? e.message : String(e) };
  }
  (self as unknown as Pick<Worker, 'postMessage'>).postMessage(response, []);
});
