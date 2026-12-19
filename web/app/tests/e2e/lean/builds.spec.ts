import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { expect, test as base, type Page } from '@playwright/test';
import catalog from '../../../src/generated/contracts.json' with { type: 'json' };
import sources from '../../../src/generated/sources.json' with { type: 'json' };
import { sandbox } from '../sandbox';

type OpenExample = (name: keyof typeof sources.snippets) => Promise<Page>;

// Each worker keeps its own compiler. Leaving the playground unmounts the
// editor and EVM. Clear saved drafts before mounting the next example.
const test = base.extend<{ open: OpenExample }, { tab: Page }>({
  tab: [
    async ({ browser }, run, worker) => {
      const tab = await browser.newPage({ baseURL: worker.project.use.baseURL! });
      try {
        await tab.goto('/docs/');
        await run(tab);
      } finally {
        await tab.close();
      }
    },
    { scope: 'worker' },
  ],
  open: async ({ tab }, run) => {
    const nav = tab.getByRole('navigation', { name: 'Main' });
    await run(async (name) => {
      await nav.getByRole('link', { name: 'Playground', exact: true }).click();
      await expect(tab.getByRole('textbox', { name: 'Program' })).toBeVisible();
      const example = tab.getByLabel('Example', { exact: true });
      await example.selectOption(name);
      await expect(example).toHaveValue(name);
      await expect(tab.locator('.diagnostics h2')).toHaveText('Ready to check');
      return tab;
    });
    await nav.getByRole('link', { name: 'Docs', exact: true }).click();
    await expect(tab).toHaveURL('/docs/');
    await tab.evaluate(() => {
      localStorage.clear();
      sessionStorage.clear();
    });
  },
});

// On a single compiler worker, run the shorter builds while UI tests
// start their browsers. Leave the longest proof for a warm compiler.
for (const name of [
  'Escrow',
  'TokenReader',
  'DoubleHash',
  'Many',
  'Airdrop',
  'ManagedLimit',
  'Quorum',
  'Verifier',
] as const) {
  test(name + ' certificate and bytecode match a fresh browser build', async ({ open }) => {
    test.setTimeout(355000);
    const page = await open(name);
    const label = page.locator('.build-result > summary');
    await expect(label).toContainText('Published build');
    await expect(label).toContainText(name);
    const key =
      name === 'Many' ? 'Tests.Gas.Loops.Multi.contract' : (`Examples.${name}.contract` as const);
    const published = catalog.published[key].artifact;
    await page.getByRole('button', { name: 'Build', exact: true }).click();
    const diagnostics = page.locator('.diagnostics');
    const verdict = diagnostics.locator('h2');
    await expect(verdict).toHaveText(/^(Build complete|Check failed)$/, { timeout: 300000 });
    expect(await verdict.innerText(), await diagnostics.innerText()).toBe('Build complete');
    await expect(label).toContainText('Draft build');
    const uri = await page.locator(`.build-result a[download="${name}.json"]`).getAttribute('href');
    const draft = JSON.parse(decodeURIComponent(uri!.split(',')[1]!));
    expect(draft).toEqual(published);

    if (name === 'TokenReader') {
      const editor = page.getByRole('textbox', { name: 'Program' });
      await editor.click();
      await page.keyboard.press('Control+a');
      await page.keyboard.insertText(
        sources.snippets.TokenReader.replace('fun _ token _ _', 'fun _ _ token _'),
      );
      await editor.press('Control+Enter');
      await expect(verdict).toHaveText('Check failed', { timeout: 60_000 });
      await expect(diagnostics).toContainText(
        'Could not prove that `spendable` may call `balanceOf`',
      );
    }

    if (name === 'Verifier') {
      const { deploy, action, output } = sandbox(page);
      await deploy(name);
      await action('verifyProof', true);
      await expect(output).toHaveText('true');
    }

    if (name === 'DoubleHash') {
      const { panel, deploy, action, output } = sandbox(page);
      await deploy(name);
      const bytes = Buffer.from('abc');
      await panel.getByLabel(/message bytes/).fill('0x' + bytes.toString('hex'));
      await action('hash256', true);
      const first = createHash('sha256').update(bytes).digest();
      await expect(output).toHaveText('0x' + createHash('sha256').update(first).digest('hex'));
    }
  });
}

test('the browser kernel checks the standalone Wrapped resource proof', async ({ open }) => {
  test.setTimeout(355_000);
  const page = await open('Wrapped');
  const editor = page.getByRole('textbox', { name: 'Program' });
  await editor.click();
  await editor.press('Control+a');
  await page.keyboard.insertText(readFileSync('../../lean/Tests/Gas/WrappedImage.lean', 'utf8'));
  await editor.press('Control+Enter');
  const diagnostics = page.locator('.diagnostics');
  const verdict = diagnostics.locator('h2');
  await expect(verdict).toHaveText(/^(File accepted|Check failed)$/, { timeout: 300_000 });
  expect(await verdict.innerText(), await diagnostics.innerText()).toBe('File accepted');
});

test('local EVM deploys the exact modified browser build', async ({ open }) => {
  test.setTimeout(355000);
  const page = await open('Counter');
  const { panel, button, output, choose, deploy, action } = sandbox(page);
  const editor = page.getByRole('textbox', { name: 'Program' });
  await expect(editor).toContainText('value += 1');
  await editor.click();
  await editor.press('Control+a');
  await page.keyboard.insertText(sources.snippets.Counter.replace('value += 1', 'value += 2'));
  await expect(button('Deploy Counter')).toHaveCount(0);
  await page.getByRole('button', { name: 'Build', exact: true }).click();
  await expect(page.locator('.diagnostics h2')).toHaveText('Build complete', { timeout: 300000 });
  await expect(panel).toContainText('Draft build');
  await deploy('Counter');
  await choose('increment');
  await action('increment');
  await choose('count');
  await action('count', true);
  await expect(output).toHaveText('2');
});

test('the browser checks an installed getter and rejects a different handler', async ({ open }) => {
  test.setTimeout(340000);
  const page = await open('Counter');
  const editor = page.getByRole('textbox', { name: 'Program' });
  const check = page.getByRole('button', { name: /Check/ });
  const verdict = page.locator('.diagnostics h2');
  await expect(editor).toContainText('count_reads');
  await check.click();
  await expect(verdict).toHaveText('File accepted', { timeout: 255000 });
  await editor.click();
  await page.keyboard.press('Control+a');
  await page.keyboard.insertText(
    sources.snippets.Counter.replace('State.store.value.load', 'pure 0'),
  );
  await editor.press('Control+Enter');
  await expect(verdict).toHaveText('Check failed', { timeout: 60000 });
  await expect(page.locator('.diagnostics pre')).toContainText('contract.handler API.count.sig');
  await page.getByRole('button', { name: 'Reset' }).click();
  await page.getByRole('button', { name: 'Discard' }).click();
  await check.click();
  await expect(verdict).toHaveText('File accepted', { timeout: 60000 });
});

test('Lean checks the draft and rejects an invalid proof', async ({ open }) => {
  test.setTimeout(540_000);
  const page = await open('Withdraw');
  await expect(page.getByRole('textbox', { name: 'Program' })).toBeVisible();
  expect(await page.evaluate(() => crossOriginIsolated)).toBe(true);
  const run = page.getByRole('button', { name: /Check/ });
  await run.click();
  await expect(page.locator('.diagnostics h2')).toHaveText('File accepted', { timeout: 260_000 });
  await page.getByRole('textbox', { name: 'Program' }).click();
  await page.keyboard.press('Control+End');
  await page.keyboard.insertText('\ntheorem bad : 1 = 2 := rfl\n');
  await page.keyboard.press('Control+Enter');
  await expect(page.locator('.diagnostics h2')).toHaveText('Check failed', { timeout: 260_000 });
  await expect(page.locator('.diagnostics pre')).toContainText('Line ');
  await expect(page.locator('.diagnostics pre')).not.toContainText('DEBUG');
});
