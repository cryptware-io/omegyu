import { test, expect } from '@playwright/test';
import trace from '../../src/generated/trace.json' with { type: 'json' };

test('the inline counter budget and block history laws run in browser Lean', async ({
  page,
  browserName,
}) => {
  test.skip(browserName !== 'chromium', 'Requires shared WebAssembly memory.');
  test.setTimeout(370_000);
  await page.goto('/docs/gas-budgets/');
  const budget = page.locator('.inline-editor').filter({ hasText: 'CounterBudget.lean' });
  const editor = budget.getByRole('textbox');
  const verdict = budget.locator('.diagnostics h2');
  await expect(editor).toContainText('certify_contract');
  await budget.getByRole('button', { name: 'Check', exact: true }).click();
  await expect(verdict).toHaveText(/File accepted|Check failed/, { timeout: 220_000 });
  expect(await budget.locator('.diagnostics').innerText()).toContain('File accepted');
  await budget.getByRole('button', { name: 'Edit' }).click();
  const before = await editor.innerText();
  await editor.press('Control+a');
  await page.keyboard.insertText(before.replace('22_227', '22_226'));
  await editor.press('Control+Enter');
  await expect(verdict).toHaveText('Check failed', { timeout: 65_000 });
  await expect(budget.locator('.diagnostics')).toContainText('declared: gas 22226');
  await expect(budget.locator('.diagnostics')).toContainText('inferred: gas 22227');

  await page.getByRole('link', { name: 'Pectra execution', exact: true }).click();
  const archive = page.locator('.inline-editor').filter({ hasText: 'archived_grandparent' });
  await archive.getByRole('button', { name: 'Check', exact: true }).click();
  await expect(archive.locator('.diagnostics h2')).toHaveText('File accepted', { timeout: 65_000 });
});

test('the Solidity lessons explain dispatch, expiry, sum types, reentry, counterexamples and budgets', async ({
  page,
}) => {
  await page.route('**/runtime/*.bin', (r) => r.abort());
  await page.setViewportSize({ width: 320, height: 730 });
  const lesson = page.locator('.lesson');
  const outcome = lesson.locator('output');
  const choose = (name: string) => lesson.getByRole('button', { name, exact: true }).click();
  const open = async (slug: string) => {
    await page.goto('/docs/' + slug + '/');
    await expect(page.locator('.cm-editor').first()).toBeAttached();
    await expect(lesson).toBeVisible();
    expect(await page.evaluate(() => document.body.scrollWidth)).toBe(320);
  };
  await open('from-solidity');
  await expect(lesson).toContainText(trace.read.input);
  await choose('increment()');
  await expect(lesson).toContainText(trace.first.input);
  await expect(outcome).toContainText('Writes 8');
  await open('mappings');
  await expect(outcome).toContainText('Allowed');
  await lesson.getByRole('slider').press('ArrowRight');
  await expect(outcome).toContainText('Expired');
  await choose('Vote');
  await expect(outcome).toContainText('No grant');
  await open('sum-types');
  await choose('Committee');
  await expect(outcome).toContainText('No account field');
  await open('modifiers');
  await choose('Call settle()');
  await expect(outcome).toContainText('Nested call rejected');
  await open('contract-laws');
  await choose('Cap at 1');
  await expect(outcome).toContainText('Counterexample');
  await choose('Stored value 1');
  await expect(outcome).toContainText('Matches this state');
  await open('gas-budgets');
  await expect(outcome).toContainText('Fits exactly');
  await choose('22,226');
  await expect(outcome).toContainText('Short by 1');
  await expect(lesson.locator('.gas-units [data-covered="false"]')).toHaveCount(1);
  await choose('23,227');
  await expect(outcome).toContainText('1,000 gas to spare');
  await open('execution');
  await expect(outcome).toContainText('BLOCKHASH returns zero');
  await expect(outcome).toContainText('EIP-2935 returns the hash');
  await choose('256');
  await expect(outcome).toContainText('BLOCKHASH returns the hash');
  await choose('8,191');
  await expect(outcome).toContainText('EIP-2935 returns the hash');
  await choose('8,192');
  await expect(outcome).toContainText('EIP-2935 reverts');
});
