import { test, expect } from './ui';
import { apiDefinition, counterPosition } from './counter';

test('a Lean excerpt keeps its surrounding file through editing and expansion', async ({
  page,
}) => {
  await page.goto('/docs/data-types/');
  const bench = page.locator('.inline-editor').filter({ hasText: 'Vault.lean' }).first();
  const editor = bench.getByRole('textbox');
  await expect(editor).toContainText('def withdraw');
  await bench.getByRole('button', { name: 'Edit' }).click();
  await editor.press('Control+Home');
  await page.keyboard.insertText('-- changed\n');
  await bench.getByText('Full file', { exact: true }).first().click();
  await expect(editor).toContainText('changed');
  await editor.press('Control+Home');
  await expect(editor).toContainText('import Omegyu');
  await bench.getByText('Rewind').click();
  await expect(editor).toContainText('def withdraw');
  await expect(editor).not.toContainText('changed');
});

test('published hovers, definition links and stable copy controls work before Lean starts', async ({
  page,
  context,
}) => {
  await page.goto('/docs/first-contract/');
  const panel = page.locator('.inline-editor').first();
  const editor = panel.getByRole('textbox');
  await expect(editor).toHaveAttribute('aria-readonly', 'true');
  const word = editor.getByText('View', { exact: true }).first();
  await word.hover();
  await expect(page.locator('.lean-note')).toContainText('Omegyu.View');
  await expect(page.locator('.lean-note code .lean-type').first()).toHaveText('Omegyu');
  await expect(page.locator('.lean-note > div')).toContainText('method that only reads');
  await page.mouse.move(1, 1);
  expect(await page.locator('.lean-note').count()).toBe(0);
  const destination = context.waitForEvent('page');
  await word.click({ modifiers: ['Control'] });
  const tab = await destination;
  await expect(tab).toHaveURL(/source\/\?module=Omegyu.Dsl.Deriving.Interface#L\d+/);
  await expect(tab.locator('.selected-line')).toContainText('View');
  await expect(tab.locator('.explorer a[aria-current]')).toHaveText('Interface.lean');
  await expect(tab.locator('.source-view .cm-content')).toBeFocused();
  await tab.close();
  const usage = editor.getByText('API', { exact: true }).nth(1);
  await usage.click({ modifiers: ['Control'] });
  await expect(panel.locator('.cm-activeLine')).toContainText('structure API');
  expect(context.pages()).toHaveLength(1);
  const output = page.locator('.build-result').first();
  await expect(output).not.toHaveAttribute('open');
  await output.getByText('Published build').click();
  const hash = output.locator('.digest code');
  await hash.scrollIntoViewIfNeeded();
  const before = await hash.boundingBox();
  await output.locator('.digest button').click();
  expect(await hash.boundingBox()).toEqual(before);
  await panel.getByRole('button', { name: 'Edit' }).click();
  await expect(editor).toHaveAttribute('aria-readonly', 'false');
});

test('Vim keys persist across editors, start in normal mode and follow definitions', async ({
  page,
}) => {
  await page.goto('/docs/first-contract/');
  const controls = page.getByRole('checkbox', { name: 'Vim' });
  const panel = page.locator('.inline-editor').first();
  const editor = panel.getByRole('textbox');
  await expect(controls.first()).not.toBeChecked();
  await controls.first().check();
  await expect(controls.nth(1)).toBeChecked();
  const mode = panel.locator('.vim-mode');
  await expect(mode).toHaveText('normal');
  await expect(editor).toBeFocused();
  await page.keyboard.press('i');
  await expect(mode).toHaveText('insert');
  await page.keyboard.insertText('-- Vim edit\n');
  await expect(editor).toContainText('Vim edit');
  await editor.press('Escape');
  await editor.press('k');
  await editor.press('d');
  await editor.press('d');
  await expect(editor).not.toContainText('Vim edit');
  await expect(mode).toHaveText('normal');
  await panel.getByRole('button', { name: 'Rewind' }).click();
  await page.mouse.move(1, 1);
  await editor.focus();
  await page.keyboard.type(counterPosition('API.Impl').vim);
  await expect(page.locator('.lean-note')).toContainText('Counter.API.Impl');
  await editor.getByText('View', { exact: true }).first().hover();
  await expect(page.locator('.lean-note')).toContainText('Omegyu.View');
  await editor.press('l');
  await expect(page.locator('.lean-note')).toContainText('Counter.API.Impl');
  await editor.press('i');
  await expect(page.locator('.lean-note')).toHaveCount(0);
  await editor.press('Escape');
  await editor.press('l');
  await expect(page.locator('.lean-note')).toContainText('Counter.API.Impl');
  await editor.press('g');
  await editor.press('d');
  await expect(panel.locator('.cm-activeLine')).toContainText('structure API');
  await page.keyboard.type(counterPosition('View U256').vim);
  await expect(page.locator('.lean-note')).toContainText('Omegyu.View');
  const destination = page.context().waitForEvent('page', { timeout: 6000 });
  await editor.press('g');
  await editor.press('d');
  const tab = await destination;
  await expect(tab).toHaveURL(/module=Omegyu.Dsl.Deriving.Interface#L\d+/);
  const source = tab.locator('.source-view .cm-content');
  const libraryVim = tab.getByRole('checkbox', { name: 'Vim' });
  await expect(source).toBeFocused();
  await expect(libraryVim).toBeChecked();
  await expect(tab.locator('.vim-mode')).toHaveText('normal');

  // Keep the definition open to check that the preference syncs across tabs.
  await page.goto('/playground/?example=Counter');
  await expect(controls.first()).toBeEnabled();
  await expect(controls.first()).toBeChecked();
  await expect(page.locator('.vim-mode')).toHaveText('normal');
  await libraryVim.uncheck();
  await expect(source).toHaveAttribute('aria-readonly', 'true');
  await expect(controls.first()).not.toBeChecked();
  await tab.reload();
  await expect(libraryVim).toBeEnabled();
  await expect(libraryVim).not.toBeChecked();
  await tab.close();
});

test('Vim keeps a definition card clickable after keyboard and mouse movement', async ({
  page,
}) => {
  await page.goto('/source/?module=Counter');
  await page.getByRole('checkbox', { name: 'Vim' }).check();
  const editor = page.locator('.reader').getByRole('textbox', { name: 'Program' });
  await page.mouse.move(1, 1);
  await editor.focus();
  await page.keyboard.type(counterPosition('API.Impl').vim);
  const hint = page.locator('.lean-note');
  await expect(hint).toContainText('Counter.API.Impl');
  const button = hint.getByRole('button', { name: 'Go to definition' });
  const box = (await button.boundingBox())!;
  // Travel from outside the editor to a keyboard-triggered card.
  await page.mouse.move(box.x + box.width / 2, box.y + box.height / 2, { steps: 18 });
  await button.click({ timeout: 5000 });
  await expect(page).toHaveURL(apiDefinition);
  await expect(page.locator('.selected-line')).toContainText('structure API');
  await editor.getByText('View', { exact: true }).first().hover();
  await expect(hint).toContainText('Omegyu.View');
  const [tab] = await Promise.all([
    page.context().waitForEvent('page', { timeout: 8000 }),
    hint.getByRole('link', { name: 'Go to definition' }).click({ timeout: 6000 }),
  ]);
  await expect(tab).toHaveURL(/module=Omegyu.Dsl.Deriving.Interface#L\d+/);
  await expect(tab.locator('.source-view .cm-content')).toBeFocused();
  await tab.close();
});

for (const example of ['Withdraw', 'Access', 'Bitmap', 'Message']) {
  test(`${example} restores the hover on reload without mouse input`, async ({ page }) => {
    await page.goto('/playground/?example=' + example);
    const selected = page.getByLabel('Example', { exact: true });
    await expect(selected).toHaveValue(example);
    const nat = page.locator('.cm-content').getByText('Nat', { exact: true }).first();
    await nat.hover();
    await expect(page.locator('.lean-note')).toContainText('Nat : Type');
    await page.reload();
    await expect(selected).toHaveValue(example);
    await expect(page.locator('.lean-note')).toContainText('Nat : Type');
  });
}
