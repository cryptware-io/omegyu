import { test, expect } from './ui';

test('the guide links to the bytes for the published counter', async ({ page, request }) => {
  await page.goto('/');
  await page.getByRole('link', { name: /Write a contract/ }).click();
  await expect(
    page.locator('article .cm-content').filter({ hasText: 'structure API' }),
  ).toContainText('deriving Interface');
  await page.getByRole('link', { name: 'artifact', exact: true }).click();
  const link = page.getByRole('link', { name: /JSON artifact/ });
  await expect(link).toHaveAttribute('href', '/artifacts/?file=Counter.json');
  const artifact = await (await request.get('/sources/Counter.json')).json();
  await expect(page.getByRole('textbox', { name: 'deployedBytecode' })).toHaveText(
    artifact.deployedBytecode,
  );
  expect(artifact.abi.map((entry: { name?: string }) => entry.name).filter(Boolean)).toEqual([
    'count',
    'increment',
  ]);
  await page.keyboard.press('Control+k');
  await page
    .getByRole('searchbox')
    .or(page.getByRole('textbox', { name: 'Search pages' }))
    .fill('compiler');
  await page.keyboard.press('Enter');
  await expect(page.locator('article')).toContainText('partial correctness');
});

test('Lasm runs the published functions and preserves separate Lean drafts', async ({ page }) => {
  await page.goto('/playground/?example=Withdraw');
  const output = page.locator('output');
  await expect(output).toHaveText('Paid 35 / balance 65');
  await page.getByLabel('Withdrawal amount').fill('101');
  await expect(output).toContainText('Rejected');
  await output.scrollIntoViewIfNeeded();
  const editor = page.getByRole('textbox', { name: 'Program' });
  await editor.click();
  await page.keyboard.press('Control+End');
  await page.keyboard.insertText('-- my draft');
  const choose = page.getByLabel('Example', { exact: true });
  for (const [id, text] of [
    ['Access', 'Stored value 50'],
    ['Bitmap', 'Slot 2 / bit 1'],
    ['Message', 'Settled 100'],
  ] as const) {
    await choose.selectOption(id);
    await expect(output).toHaveText(text);
    await expect(editor).not.toContainText('my draft');
  }
  await page.reload();
  await expect(editor).toContainText('my draft');
  await page.getByRole('button', { name: 'Reset' }).click();
  await page.getByRole('button', { name: 'Discard' }).click();
  await expect(editor).not.toContainText('my draft');
});
