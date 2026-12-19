import { test, expect } from '@playwright/test';
import assets from '../../../src/generated/checker.json' with { type: 'json' };

const amount = (assets.bytes / 1e6).toFixed(1);

test('an unreadable slice of a shared library file still lets Lean check Airdrop', async ({
  page,
}) => {
  test.setTimeout(240000);
  const worker = page.waitForEvent('worker', (w) => w.url().endsWith(assets.worker));
  await page.goto('/source/?module=Tests.Airdrop');
  await expect(page.getByLabel('Editor setup')).toContainText('Lean is ready', { timeout: 120000 });
  const compiler = await worker;
  // Chromium can reject a slice after a reload while the original Blob is readable.
  await compiler.evaluate(`{
    const reader = FileReaderSync.prototype;
    const read = reader.readAsArrayBuffer;
    reader.readAsArrayBuffer = function () {
      reader.readAsArrayBuffer = read;
      self.missedSlice = true;
      throw new DOMException('Unreadable slice', 'NotReadableError');
    };
  }`);
  await page.getByRole('button', { name: 'Check', exact: true }).click();
  const result = page.locator('.diagnostics h2');
  await expect(result).toHaveText(/File accepted|Check failed/, { timeout: 110000 });
  expect(await result.textContent()).toBe('File accepted');
  expect(await compiler.evaluate('self.missedSlice')).toBe(true);
});

test('Lean setup shows streaming byte progress across pages and reuses the cache after reload', async ({
  page,
}) => {
  test.setTimeout(300000);
  let downloads = 0;
  page.on('request', (request) => {
    if (request.url().endsWith('.bin')) downloads++;
  });
  await page.goto('/');
  const notice = page.getByLabel('Editor setup');
  const bar = notice.getByRole('progressbar');
  await expect(notice).toContainText('Hover info ready');
  await expect(notice).toContainText('Downloading Lean');
  await expect(notice.locator('.setup-loading')).toBeVisible();
  await expect(bar).toHaveAttribute('value', /^[1-9]\d*$/);
  expect(Number(await bar.getAttribute('value'))).toBeLessThan(assets.bytes);
  await expect(notice).toContainText('/ ' + amount + ' MB');
  await page.getByRole('link', { name: 'Playground', exact: true }).click();
  await expect(notice).toContainText('Lean is ready', { timeout: 135000 });
  await expect(notice).toContainText(amount + ' MB downloaded');
  await expect(bar).toHaveCount(0);
  const cold = downloads;
  expect(cold).toBe(assets.binary.length + assets.core.length + assets.library.length);
  // Exercise the persistent cache and its repair path even if Chromium
  // keeps the original decoder pool alive across a document refresh.
  await page.addInitScript(() =>
    Object.defineProperty(window, 'SharedWorker', { value: undefined }),
  );
  await page.reload();
  await expect(notice).toContainText('Starting Lean from cache');
  await expect(notice.locator('.setup-warm')).toBeVisible();
  await expect(notice).not.toContainText(/download/i);
  const height = await notice.evaluate((node) => node.getBoundingClientRect().height);
  await expect(notice).toContainText('Lean is ready', { timeout: 135000 });
  await expect(bar).toHaveCount(0);
  expect(await notice.evaluate((node) => node.getBoundingClientRect().height)).toBe(height);
  await expect(notice).not.toContainText(/download/i);
  await expect(notice).toContainText(amount + ' MB from cache');
  expect(downloads).toBe(cold);
  await expect(notice).toBeHidden({ timeout: 7000 });

  // A damaged hit and an evicted chunk both count towards the new download.
  const [bad, absent] = assets.binary as [string, string, ...string[]];
  await page.evaluate(
    async ([damaged, removed]) => {
      const cache = await caches.open('omegyu-lean-1');
      await cache.put(damaged, new Response('invalid'));
      await cache.delete(removed);
    },
    [bad, absent] as const,
  );
  const sizes: Record<string, number> = assets.sizes;
  const missing = sizes[bad]! + sizes[absent]!;
  const release = Promise.withResolvers<void>();
  await page.route('**/runtime/*.bin', async (route) => {
    await release.promise;
    await route.continue();
  });
  try {
    await page.reload();
    await expect(notice).toContainText('Downloading missing files');
    await expect(bar).toHaveAttribute('max', String(missing));
    await expect(notice).toContainText('/ ' + (missing / 1e6).toFixed(1) + ' MB');
  } finally {
    release.resolve();
  }
  await expect(notice).toContainText('Lean is ready', { timeout: 135000 });
  await expect(bar).toHaveCount(0);
  await expect(notice).toContainText((missing / 1e6).toFixed(1) + ' MB downloaded');
  expect(downloads).toBe(cold + 2);
});

test('tabs reuse verified files, check different drafts and survive the first tab closing', async ({
  page,
  context,
}) => {
  test.setTimeout(240000);
  const url = '/playground/?example=Counter';
  const limit = { timeout: 100000 };
  await page.goto(url);
  await expect(page.getByLabel('Editor setup')).toContainText('Lean is ready', limit);
  // Disk reuse would hide a missing connection to the live decoder pool.
  expect(await page.evaluate(() => caches.delete('omegyu-lean-1'))).toBe(true);
  const downloads: string[] = [];
  await context.route('**/runtime/*.bin', (route) => {
    downloads.push(route.request().url());
    return route.abort();
  });
  async function open() {
    const tab = await context.newPage();
    await tab.goto(url);
    const notice = tab.getByLabel('Editor setup');
    await expect(notice).toContainText('Lean is ready', limit);
    await expect(notice).toContainText(amount + ' MB from cache');
    return tab;
  }
  const other = await open();
  await other.getByRole('textbox', { name: 'Program' }).click();
  await other.keyboard.press('Control+End');
  await other.keyboard.insertText('\ntheorem bad : 1 = 2 := rfl\n');
  await Promise.all(
    [page, other].map((tab) => tab.getByRole('button', { name: 'Check', exact: true }).click()),
  );
  await expect(page.locator('.diagnostics h2')).toHaveText('File accepted', limit);
  await expect(other.locator('.diagnostics h2')).toHaveText('Check failed', limit);
  await expect(other.locator('.diagnostics pre')).toContainText('1 = 2');
  await page.close();
  const third = await open();
  await third.close();
  expect(downloads).toEqual([]);
});
