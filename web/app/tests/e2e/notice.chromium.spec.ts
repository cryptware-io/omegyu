import { test, expect } from '@playwright/test';
import assets from '../../src/generated/checker.json' with { type: 'json' };

test('a shared decoder rejects memory entries under the wrong content address', async ({
  page,
}) => {
  await page.route('**/runtime/*.bin', (route) => route.abort());
  await page.goto('/');
  const result = await page.evaluate(async (url) => {
    const worker = new SharedWorker(url, { name: 'integrity-test' });
    function request(data: object) {
      return new Promise<Blob | Map<string, Blob> | null>((resolve) => {
        const { port1, port2 } = new MessageChannel();
        port1.addEventListener('message', (event) => {
          port1.close();
          resolve(event.data);
        });
        port1.start();
        worker.port.postMessage(data, [port2]);
      });
    }
    const stream = new Blob(['test']).stream().pipeThrough(new CompressionStream('gzip'));
    const input = await new Response(stream).arrayBuffer();
    const hash = new Uint8Array(await crypto.subtle.digest('SHA-256', input));
    const path =
      '/runtime/' +
      Array.from(hash.slice(0, 12), (b) => b.toString(16).padStart(2, '0')).join('') +
      '.bin';
    const wrong = await request({
      kind: 'unpack',
      path: '/runtime/000000000000000000000000.bin',
      input,
    });
    const right = await request({ kind: 'unpack', path, input });
    const list = await request({ kind: 'list' });
    worker.port.close();
    return [
      wrong === null,
      right instanceof Blob && (await right.text()),
      list instanceof Map && list.size,
    ];
  }, assets.worker);
  expect(result).toEqual([true, 'test', 1]);
});

test('A damaged compiler download leaves published hover info usable', async ({ page }) => {
  await page.route('**' + assets.binary[0], (route) => route.fulfill({ body: 'invalid data' }));
  await page.goto('/playground/?example=Withdraw');
  const notice = page.getByLabel('Editor setup');
  await expect(notice).toContainText('Lean could not start');
  await expect(notice).toContainText('Hover info ready');
  await expect(notice.getByRole('progressbar')).toHaveCount(0);
  await notice.getByRole('button', { name: 'Dismiss progress' }).click();
  await expect(notice).toBeHidden();
  await page.locator('.cm-content').getByText('Nat', { exact: true }).first().hover();
  await expect(page.locator('.lean-note')).toContainText('Nat : Type');
});

test.describe('Startup on touch devices', () => {
  test.use({ hasTouch: true, viewport: { width: 360, height: 800 } });
  for (const path of [
    '/',
    '/docs/storage/',
    '/source/',
    '/source/?module=Counter',
    '/artifacts/',
    '/playground/',
  ]) {
    test('Lean starts on refresh with Data Saver at ' + path, async ({ page }) => {
      await page.addInitScript(() => {
        Object.defineProperty(navigator, 'deviceMemory', { value: 4 });
        Object.defineProperty(navigator, 'connection', {
          value: { effectiveType: '3g', saveData: true },
        });
      });
      // Keep the download in flight so the test can inspect the notice on
      // both visits without transferring the entire library.
      const finish = Promise.withResolvers<void>();
      await page.route('**/runtime/*.bin', async (route) => {
        await finish.promise;
        await route.abort();
      });
      const notice = page.getByLabel('Editor setup');
      try {
        for (const refresh of [false, true]) {
          const request = page.waitForRequest('**/runtime/*.bin', { timeout: 8000 });
          if (refresh) await page.reload();
          else await page.goto(path);
          await request;
          await expect(notice.getByRole('progressbar')).toBeVisible();
          await expect(notice).toBeInViewport({ ratio: 1 });
          if (path !== '/artifacts/') await expect(notice).toContainText('Hover info ready');
          const bounds = await notice.boundingBox();
          expect(bounds!.width).toBe(314);
          expect(bounds!.height).toBeLessThan(80);
          await notice.getByRole('button', { name: 'Dismiss progress' }).click();
          await expect(notice).toBeHidden();
        }
      } finally {
        finish.resolve();
      }
    });
  }
});

test('A host without cross-origin isolation explains why Lean cannot start', async ({ page }) => {
  await page.route('**/source/', async (route) => {
    const response = await route.fetch();
    const headers = response.headers();
    delete headers['cross-origin-opener-policy'];
    await route.fulfill({ response, headers });
  });
  await page.goto('/source/');
  expect(await page.evaluate(() => crossOriginIsolated)).toBe(false);
  const notice = page.getByLabel('Editor setup');
  await expect(notice).toContainText('Lean requires cross-origin isolation');
  await expect(notice.getByRole('progressbar')).toHaveCount(0);
});

test('Slow hover info updates the notice independently of Lean', async ({ page }) => {
  const loading = Promise.withResolvers<void>();
  await page.route('**/runtime/*.bin', (route) => route.abort());
  await page.route('**/sources/hover-*.json', async (route) => {
    await loading.promise;
    await route.continue();
  });
  await page.goto('/playground/?example=Withdraw');
  const notice = page.getByLabel('Editor setup');
  await expect(notice).toContainText('Loading hover info');
  await page.setViewportSize({ width: 360, height: 800 });
  await page.getByRole('button', { name: 'Switch color theme' }).click();
  await expect(notice).toBeInViewport({ ratio: 1 });
  loading.resolve();
  await expect(notice).toContainText('Hover info ready');
  await expect(notice).toBeHidden({ timeout: 9000 });
});
