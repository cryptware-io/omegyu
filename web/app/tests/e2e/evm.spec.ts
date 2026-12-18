import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { expect, test, type Page } from '@playwright/test';
import catalog from '../../src/generated/contracts.json' with { type: 'json' };
import sources from '../../src/generated/sources.json' with { type: 'json' };
import { users } from '../../src/evm/model';

function sandbox(page: Page) {
  const panel = page.getByRole('region', { name: 'Local EVM' });
  const button = (name: string) => panel.getByRole('button', { name, exact: true });
  const result = panel.locator('.evm-result');
  const output = result.locator('output');
  const instance = panel.getByLabel('Contract instance');
  const method = panel.getByLabel('Method', { exact: true });
  const choose = async (name: string) => {
    const option = method.locator('option').filter({ hasText: new RegExp('^' + name + '\\(') });
    await method.selectOption((await option.getAttribute('value'))!);
  };
  const deploy = async (name: string) => {
    await button('Deploy ' + name).click();
    await expect(result).toContainText('Deploy ' + name + ' / Success');
    return instance.inputValue();
  };
  const action = async (name: string, read = false, status = 'Success') => {
    await (read ? button('Read') : button('Send')).click();
    await expect(result).toContainText(name + ' / ' + status);
  };
  return { panel, button, result, output, instance, choose, deploy, action };
}

for (const width of [1280, 390])
  test('local EVM can deploy and call without waiting for Lean at ' + width, async ({ page }) => {
    await page.setViewportSize({ width, height: 844 });
    await page.route('**/runtime/*.bin', (r) => r.abort());
    await page.goto('/playground/');
    const { panel, button, output, choose, deploy, action } = sandbox(page);
    if (width < 940) await page.getByRole('link', { name: 'Deploy & interact' }).click();
    await deploy('Counter');
    await action('count', true);
    await expect(output).toHaveText('0');
    await choose('increment');
    await action('increment');
    await choose('count');
    await action('count', true);
    await expect(output).toHaveText('1');
    expect(await page.evaluate(() => document.body.scrollWidth)).toBe(width);
    await button('Clear chain').click();
    await button('Delete').click();
    await expect(button('Deploy Counter')).toBeVisible();
    await expect(panel.getByLabel('Method', { exact: true })).toHaveCount(0);
    await page.locator('.build-result > summary').click();
    await page.locator('.bounds > summary').click();
    await expect(page.locator('.bounds')).toContainText('22,227');
    expect(await page.evaluate(() => document.body.scrollWidth)).toBe(width);
  });

test('resource guide opens the kernel proofs for the quoted bounds', async ({ page }) => {
  await page.route('**/runtime/*.bin', (r) => r.abort());
  for (const [label, theorem] of [
    ['Compile.gas_equation', 'gas_equation'],
    ['instruction lookup proof', 'image_eq'],
    ['Build.boundedByReply', 'boundedByReply'],
  ] as const) {
    await page.goto('/docs/resources/');
    const link = page.getByRole('link', { name: label, exact: true });
    await expect(link).toBeVisible();
    for (const width of [1280, 320]) {
      await page.setViewportSize({ width, height: 840 });
      expect(await page.evaluate(() => document.body.scrollWidth)).toBe(width);
    }
    await link.click();
    await expect(page.locator('.selected-line')).toContainText('theorem ' + theorem);
  }
});

test('the browser kernel checks the standalone Wrapped resource proof', async ({
  page,
  browserName,
}) => {
  test.skip(browserName !== 'chromium', 'Requires shared WebAssembly memory.');
  test.setTimeout(355_000);
  await page.goto('/playground/?example=Wrapped');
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

test('Escrow certificate prices replies and keeps child execution separate', async ({ page }) => {
  await page.route('**/runtime/*.bin', (r) => r.abort());
  await page.goto('/playground/?example=Escrow');
  await expect(page.locator('.build-result > summary')).toContainText('Escrow');
  await page.locator('.build-result > summary').click();
  await page.locator('.bounds > summary').click();
  const table = page.locator('.bounds');
  const row = table.getByRole('row').filter({ hasText: 'fund(uint256)' });
  // The variable token address can require a cold delegation lookup under EIP-7702.
  await expect(row).toContainText('29,053 + 3r + M(m) + calls');
  await expect(row).toContainText('max(4, r)');
  await expect(table).not.toContainText('Above block limit');
  const input = table.getByRole('textbox', { name: 'Largest reply bytes' });
  for (const [n, local, memory] of [
    [0, '29,065', '4'],
    [32, '29,068', '4'],
    [33, '29,071', '4'],
    [4096, '29,853', '128'],
  ] as const) {
    await input.fill(String(n));
    await expect(row.getByRole('cell').nth(1)).toHaveText(local + ' + calls');
    await expect(row.getByRole('cell').nth(3)).toHaveText(memory);
  }
  await input.fill('-1');
  await expect(input).toHaveAttribute('aria-invalid', 'true');
  await table.getByRole('button', { name: 'Clear' }).click();
  await expect(row).toContainText('3r + M(m)');
  for (const width of [1280, 390, 320]) {
    await page.setViewportSize({ width, height: 840 });
    expect(await page.evaluate(() => document.body.scrollWidth)).toBe(width);
  }
  await page.getByLabel('Example', { exact: true }).selectOption('DoubleHash');
  await expect(table).toContainText('Estimate too loose');
  await expect(input).toHaveCount(0);
});

for (const name of [
  'Airdrop',
  'ManagedLimit',
  'Escrow',
  'TokenReader',
  'Quorum',
  'DoubleHash',
  'Many',
  'Verifier',
] as const) {
  test(
    name + ' certificate and bytecode match a fresh browser build',
    async ({ page, browserName }) => {
      test.skip(browserName !== 'chromium', 'Requires shared WebAssembly memory.');
      test.setTimeout(355000);
      await page.goto('/playground/?example=' + name);
      const label = page.locator('.build-result > summary');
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
      const uri = await page
        .locator(`.build-result a[download="${name}.json"]`)
        .getAttribute('href');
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
    },
  );
}

test('local EVM keeps addresses, events, accounts and reverted state across examples', async ({
  page,
}) => {
  await page.route('**/runtime/*.bin', (r) => r.abort());
  await page.goto('/playground/?example=Token');
  const { panel, output, result, instance, choose, deploy, action } = sandbox(page);
  const { address: bob } = users[1];
  await panel.getByLabel(/Initial supply/).fill('9007199254740993');
  const token = await deploy('Token');
  await choose('totalSupply');
  await action('totalSupply', true);
  await expect(output).toHaveText('9007199254740993');
  await page.getByLabel('Example', { exact: true }).selectOption('Escrow');
  await panel.getByLabel(/Token address/).selectOption(token);
  await panel.getByLabel(/Seller address/).selectOption(bob);
  await panel.getByLabel(/Expiry/).fill('100');
  const escrow = await deploy('Escrow');
  await instance.selectOption(token);
  await choose('approve');
  await panel.getByLabel(/spender address/).selectOption(escrow);
  await panel.getByLabel(/value uint256/).fill('57');
  await action('approve');
  await instance.selectOption(escrow);
  await choose('fund');
  await panel.getByLabel(/amount uint256/).fill('57');
  await action('fund');
  await result.locator('summary').click();
  await expect(result).toContainText('Token.Transfer(');
  await panel.getByLabel('Sender', { exact: true }).selectOption(bob);
  await choose('settle');
  await action('settle', false, 'Reverted');
  await expect(output).toContainText('NotBuyer()');
  await choose('balance');
  await action('balance', true);
  await expect(output).toHaveText('57');
  await choose('settle');
  await panel.locator('.evm-clock summary').click();
  await panel.getByLabel('Time in seconds').fill('100');
  await action('settle');
  await choose('balance');
  await action('balance', true);
  await expect(output).toHaveText('0');
  await instance.selectOption(token);
  await choose('balanceOf');
  await panel.getByLabel(/account address/).selectOption(users[0].address);
  await action('balanceOf', true);
  await expect(output).toHaveText('9007199254740993');
});

test('the Prague verifier checks all three published BLS12-381 vectors', async ({ page }) => {
  await page.route('**/runtime/*.bin', (r) => r.abort());
  await page.goto('/docs/groth16/');
  await page.getByRole('link', { name: 'Deploy the verifier', exact: true }).click();
  const { panel, deploy, action, output, result } = sandbox(page);
  const key = JSON.parse(await panel.locator('textarea').inputValue());
  await page.locator('.build-result > summary').click();
  await page.locator('.bounds > summary').click();
  const row = page.locator('.bounds').getByRole('row').filter({ hasText: 'verifyProof(' });
  await expect(row.getByRole('cell').nth(1)).toHaveText('229,710');
  await expect(row.getByRole('cell').nth(2)).toHaveText('30');
  await expect(row.getByRole('cell').nth(3)).toHaveText('144');
  await deploy('Verifier');
  await expect(result).toContainText('656,217 gas');
  await action('verifyProof', true);
  await expect(output).toHaveText('true');
  await expect(result).toContainText('242,348 gas');
  const signals = panel.getByLabel(/signals uint256/);
  await signals.fill('[999, 5]');
  await action('verifyProof', true);
  await expect(output).toHaveText('false');
  await expect(result).toContainText('242,360 gas');
  await signals.fill('[15, 5]');
  const sample = panel.locator('.evm-sample');
  await sample.locator('summary').click();
  const input = sample.locator('textarea');
  const proof = JSON.parse(await input.inputValue());
  proof[0] = key[0];
  await input.fill(JSON.stringify(proof));
  await action('verifyProof', true);
  await expect(result).toContainText('242,348 gas');
  await expect(output).toHaveText('false');
});

test('local EVM deploys the Lean treasury sample and checks a committee vote', async ({ page }) => {
  await page.route('**/runtime/*.bin', (r) => r.abort());
  await page.goto('/playground/?example=Quorum');
  const { panel, deploy, choose, action, output } = sandbox(page);
  const digest = '0x' + '00'.repeat(31) + '7b';
  const sample = panel.locator('.evm-sample');
  const input = sample.locator('textarea');
  await expect(input).toBeHidden();
  await sample.locator('summary').click();
  const nodes = await input.inputValue();
  expect(JSON.parse(nodes)).toHaveLength(7);
  await input.fill('[]');
  await expect(sample.locator('summary')).toContainText('Custom JSON');
  await input.fill(nodes);
  await sample.locator('summary').click();
  await deploy('Quorum');
  for (const [i, user] of users.slice(0, 3).entries()) {
    await panel.getByLabel('Sender', { exact: true }).selectOption(user.address);
    await choose('approveHash');
    await panel.getByLabel(/digest bytes32/).fill(digest);
    await action('approveHash');
    if (i === 0) continue;
    await choose('isValidSignature');
    await panel.getByLabel(/hash bytes32/i).fill(digest);
    await panel.getByLabel(/signature bytes/i).fill('0x');
    await action('isValidSignature', true);
    await expect(output).toHaveText(i === 1 ? '0xffffffff' : '0x1626ba7e');
  }
});

test('local EVM deploys the exact modified browser build', async ({ page, browserName }) => {
  test.skip(browserName !== 'chromium', 'Requires shared WebAssembly memory.');
  test.setTimeout(355000);
  await page.goto('/playground/');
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
