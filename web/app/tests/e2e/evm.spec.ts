import { expect, test } from './ui';
import { sandbox } from './sandbox';
import { users } from '../../src/evm/model';

for (const width of [1280, 390])
  test('local EVM can deploy and call without waiting for Lean at ' + width, async ({ page }) => {
    await page.setViewportSize({ width, height: 844 });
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

test('Escrow certificate prices replies and keeps child execution separate', async ({ page }) => {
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

test('local EVM keeps addresses, events, accounts and reverted state across examples', async ({
  page,
}) => {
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
