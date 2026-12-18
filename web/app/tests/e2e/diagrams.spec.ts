import { test, expect } from '@playwright/test';

test.beforeEach(async ({ page }) => {
  await page.route('**/runtime/*.bin', (route) => route.abort());
  await page.setViewportSize({ width: 320, height: 750 });
  await page.emulateMedia({ reducedMotion: 'reduce' });
});

test('changing an amount and changing the token break different guarantees', async ({ page }) => {
  await page.goto('/docs/calls/');
  await expect(page.locator('.cm-editor').first()).toBeAttached();
  const card = page.locator('.policy');
  await expect(card).toContainText('Policy allows the call');
  await expect(
    page.locator('.inline-editor').filter({ hasText: 'DoubleHash' }).first(),
  ).toContainText('.restrict');
  for (const option of ['Other token', 'Approve']) {
    await card.getByRole('button', { name: option, exact: true }).click();
    await expect(card.locator('output')).toContainText('Policy rejects the call');
    await expect(card.getByText('Mismatch', { exact: true })).toHaveCount(1);
  }
  await card.getByRole('button', { name: 'Pay 101' }).press('Enter');
  await expect(card.locator('output')).toContainText('Policy allows the call');
  await expect(card.locator('small')).toContainText('settlement law');
  expect(await page.evaluate(() => document.body.scrollWidth)).toBe(320);
});

test('the perfect tree shows both index bits and distinguishes a changed leaf', async ({
  page,
}) => {
  await page.goto('/docs/library/');
  await expect(page.locator('.cm-editor').first()).toBeAttached();
  const tree = page.locator('.lesson.opening');
  for (let i = 0; i < 4; i++) {
    const leaf = tree.getByRole('button', { name: 'Select leaf ' + i });
    await leaf.press('Enter');
    await expect(leaf).toHaveAttribute('aria-pressed', 'true');
    await expect(tree.locator('small')).toContainText(
      'Index ' + i + ' in binary is ' + i.toString(2).padStart(2, '0'),
    );
    await expect(tree.locator('output')).toContainText('Roots match');
    const sibling = tree.locator('button[data-proof="true"] b');
    await expect(sibling).toHaveText(String((1 + (i ^ 1)) * 11));
    const parent = await tree.locator('.branch[data-proof="true"] b').innerText();
    await tree.getByRole('checkbox').check();
    await expect(tree.locator('output')).toContainText('Different root');
    await expect(tree.locator('.branch[data-proof="true"] b')).toHaveText(parent);
    await tree.getByRole('checkbox').uncheck();
  }
  expect(await page.evaluate(() => document.body.scrollWidth)).toBe(320);
});

test('counter history bills a revert and carries the stored value forward', async ({ page }) => {
  await page.goto('/docs/lifetime/');
  await expect(page.locator('.cm-editor').first()).toBeAttached();
  const card = page.locator('.checkpoints');
  const buttons = card.getByRole('button');
  await expect(buttons).toHaveCount(4);
  for (const [index, effect, used, cap] of [
    [0, 'Updated 0 \u2192 1', '43,285', '43,291'],
    [1, 'Reverted 1 \u2192 1', '64,445', '64,451'],
    [2, 'Updated 1 \u2192 2', '90,630', '107,742'],
    [3, 'Read 2 \u2192 2', '113,880', '130,992'],
  ] as const) {
    await buttons.nth(index).press('Enter');
    await expect(buttons.nth(index)).toHaveAttribute('aria-pressed', 'true');
    await expect(card.locator('output')).toContainText(effect);
    await expect(card.locator('.gas-tally b')).toHaveText([used, cap]);
  }
  expect(await page.evaluate(() => document.body.scrollWidth)).toBe(320);
});
