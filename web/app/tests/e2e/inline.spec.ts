import { test, expect } from '@playwright/test';
import sources from '../../src/generated/sources.json' with { type: 'json' };
import catalog from '../../src/generated/contracts.json' with { type: 'json' };

const { snippets, artifact } = sources;

// Locate the symbol in the published source independently of Lean's hover data.
function counterPosition(text: string) {
  const lines = snippets.Counter.split('\n');
  const row = lines.findIndex((line) => line.includes(text));
  if (row < 0) throw new Error(`Missing ${text} in Counter.lean`);
  const line = row + 1;
  const column = lines[row]!.indexOf(text) + 1;
  return { line, vim: `${line}G${column}|` };
}

const apiDefinition = new RegExp(`#L${counterPosition('structure API').line}$`);

test('check and build the inline Counter, query Lean, and reuse its imports', async ({
  page,
  browserName,
}) => {
  test.skip(browserName !== 'chromium', 'Requires shared WebAssembly memory.');
  test.setTimeout(390_000);
  let requests = 0;
  page.on('request', (r) => {
    if (r.url().endsWith('.bin')) requests++;
  });
  await page.goto('/docs/first-contract/');
  const panel = page.locator('.inline-editor').first();
  const build = page.locator('.build-result').first();
  const editor = panel.getByRole('textbox');
  const size = () => panel.locator('.editor').evaluate((node) => node.clientHeight);
  await expect(editor).toContainText('structure API');
  await expect(build.locator('.abi-table')).toContainText('count() view returns (uint256)');
  const bytes = build.locator('.byte-data').filter({ hasText: 'Runtime bytecode' });
  await expect(bytes.locator('pre')).toHaveText(artifact.deployedBytecode);
  const height = await size();
  const compile = panel.getByRole('button', { name: 'Build', exact: true });
  const result = panel.locator('.diagnostics h2');
  await compile.click();
  await expect(result).toHaveText('Build complete', { timeout: 258_000 });
  expect(await size()).toBe(height);
  const downloads = requests;
  expect(downloads).toBeGreaterThan(0);
  const native = catalog.published['Counter.contract'];
  await expect(bytes.locator('pre')).toHaveText(native.artifact.deployedBytecode);
  await expect(build.locator('.digest code')).toHaveText(native.runtimeHash);
  await panel.getByRole('button', { name: 'Edit' }).click();
  await editor.press('Control+a');
  await page.keyboard.insertText(snippets.Counter.replace('value += 1', 'value += 2'));
  await expect(page.locator('.build-result').filter({ hasText: 'Counter' })).toHaveCount(0);
  await compile.click();
  await expect(result).toHaveText('Build complete', { timeout: 60_000 });
  await expect(build.locator('.digest code')).not.toHaveText(native.runtimeHash);
  await expect(bytes.locator('pre')).not.toHaveText(native.artifact.deployedBytecode);
  await panel.getByRole('button', { name: 'Rewind' }).click();
  await expect(build.locator('.digest code')).toHaveText(native.runtimeHash);
  await editor.press('Control+Enter');
  await expect(result).toHaveText('File accepted', { timeout: 60_000 });
  await editor.getByText('State', { exact: true }).last().hover();
  await expect(page.locator('.lean-note').first()).toContainText('Counter.State');
  await panel.getByRole('button', { name: 'Edit' }).click();
  await editor.press('Control+End');
  await page.keyboard.insertText('\n#check Nat.suc');
  await editor.press('Control+Space');
  await expect(page.locator('.cm-tooltip-autocomplete')).toContainText('succ');
  await page.keyboard.press('Escape');
  await page.getByRole('link', { name: 'Playground', exact: true }).click();
  const pg = page.locator('.playground');
  await pg.getByLabel('Example', { exact: true }).selectOption('Withdraw');
  await pg.getByRole('button', { name: 'Check' }).click();
  await expect(pg.locator('.diagnostics h2')).toHaveText('File accepted', { timeout: 60_000 });
  await page.setViewportSize({ width: 1440, height: 950 });
  const pane = pg.locator('.cm-editor');
  const beforeGoal = await pane.boundingBox();
  await pg.getByRole('textbox', { name: 'Program' }).getByText('unfold', { exact: true }).click();
  await expect(pg.locator('.proof-goals')).toContainText('left');
  await expect(pg.locator('.proof-goals')).toContainText('Proof complete');
  expect((await pane.boundingBox())?.height).toEqual(beforeGoal?.height);
  await page.mouse.move(0, 0);
  await page.evaluate(() => scrollTo(0, document.documentElement.scrollHeight));
  const pinned = (await pane.boundingBox())!;
  await pane.getByText('Nat', { exact: true }).last().click();
  await expect(pg.locator('.proof-goals')).toContainText('No goals left');
  expect((await pane.boundingBox())!.y).toBeCloseTo(pinned.y, 0);
  await page.mouse.move(0, 0);
  await pane.getByText('unfold', { exact: true }).click();
  await expect(pg.locator('.proof-goals')).toContainText('left');
  expect((await pane.boundingBox())!.y).toBeCloseTo(pinned.y, 0);
  expect(requests).toBe(downloads);
  await page.reload();
  await pg.getByRole('button', { name: 'Check' }).click();
  await expect(pg.locator('.diagnostics h2')).toHaveText('File accepted', { timeout: 90_000 });
  expect(requests).toBe(downloads);
});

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
  await page.route('**/runtime/*.bin', (route) => route.abort());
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
  await page.route('**/runtime/*.bin', (route) => route.abort());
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
  await expect(tab.locator('.source-view .cm-content')).toBeFocused();
  await tab.close();
  await page.goto('/playground/?example=Counter');
  await expect(controls.first()).toBeChecked();
  await page.goto('/source/?module=Counter');
  await expect(controls.first()).toBeChecked();
  await expect(page.locator('.vim-mode')).toHaveText('normal');
  await controls.first().uncheck();
  await expect(editor).toHaveAttribute('aria-readonly', 'true');
  await page.reload();
  await expect(controls.first()).not.toBeChecked();
});

test('Vim keeps a definition card clickable after keyboard and mouse movement', async ({
  page,
}) => {
  await page.route('**/runtime/*.bin', (r) => r.abort());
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

test('the library checks and builds editable source with precomputed local navigation', async ({
  page,
  browserName,
}) => {
  test.skip(browserName !== 'chromium', 'Requires shared WebAssembly memory.');
  test.setTimeout(340_000);
  await page.goto('/source/?module=Omegyu.Dsl.Deriving.Handlers');
  const library = page.locator('.source-view');
  await library.getByText('CommandElabM', { exact: true }).first().hover({ timeout: 8000 });
  await expect(page.locator('.lean-note')).toContainText('Lean.Elab.Command.CommandElabM');
  await page.getByRole('button', { name: 'Check' }).click();
  await expect(page.locator('.diagnostics h2')).toHaveText('File accepted', { timeout: 255_000 });
  await page.locator('.explorer').getByRole('link', { name: 'Counter.lean', exact: true }).click();
  const view = page.locator('.reader');
  const editor = view.getByRole('textbox', { name: 'Program' });
  const usage = editor.getByText('API', { exact: true }).nth(1);
  await usage.hover();
  await expect(page.locator('.lean-note')).toContainText('Counter.API.Impl');
  await page.locator('.lean-note button').click({ timeout: 6000 });
  await expect(page).toHaveURL(apiDefinition);
  await expect(view.locator('.selected-line')).toContainText('structure API');
  const result = view.locator('.diagnostics h2');
  await view.getByRole('button', { name: 'Check' }).click();
  await expect(result).toHaveText('File accepted', { timeout: 255_000 });
  await view.getByRole('button', { name: 'Edit' }).click();
  await editor.press('Control+a');
  await page.keyboard.insertText(snippets.Counter.replace('value += 1', 'value += 7'));
  await expect(page.locator('.build-result')).toHaveCount(0);
  await view.getByRole('button', { name: 'Build', exact: true }).click();
  await expect(result).toHaveText('Build complete', { timeout: 60_000 });
  await expect(view.locator('.digest code')).not.toHaveText(
    catalog.published['Counter.contract'].runtimeHash,
  );
  await view.getByRole('button', { name: 'Rewind' }).click();
  await expect(editor).toHaveAttribute('aria-readonly', 'true');
  await expect(view.locator('.digest code')).toHaveText(
    catalog.published['Counter.contract'].runtimeHash,
  );
});

test('small models restore cached hovers with the mouse still after reload', async ({ page }) => {
  await page.route('**/runtime/*.bin', (r) => r.abort());
  for (const example of ['Withdraw', 'Access', 'Bitmap', 'Message']) {
    await page.goto('/playground/?example=' + example);
    const nat = page.locator('.cm-content').getByText('Nat', { exact: true }).first();
    await nat.hover();
    await expect(page.locator('.lean-note')).toContainText('Nat : Type');
    await page.reload();
    await expect(page.locator('.lean-note')).toContainText('Nat : Type');
  }
});

test('a changed playground draft gets live hovers after reload without a manual check', async ({
  page,
  browserName,
}) => {
  test.skip(browserName !== 'chromium', 'Requires shared WebAssembly memory.');
  test.setTimeout(260000);
  await page.goto('/playground/?example=Withdraw');
  const program = page.getByRole('textbox', { name: 'Program' });
  await expect(program).toContainText('theorem conservation');
  await program.press('Control+a');
  await page.keyboard.insertText(snippets.Withdraw.replaceAll('debit', 'spend'));
  await page.reload();
  await program.getByText('spend', { exact: true }).first().hover();
  await expect(page.locator('.lean-note')).toContainText('Withdraw.spend', { timeout: 230000 });
  await expect(page.locator('.lean-note .lean-type').first()).toHaveText('Withdraw');
});
