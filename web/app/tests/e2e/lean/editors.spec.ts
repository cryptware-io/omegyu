import { test, expect } from '@playwright/test';
import snippets from '../../../src/generated/playground.json' with { type: 'json' };
import counter from '../../../src/generated/counter.json' with { type: 'json' };
import catalog from '../../../src/generated/contracts.json' with { type: 'json' };
import { apiDefinition } from '../counter';

const { artifact } = counter;

test('check and build the inline Counter, query Lean, and reuse its imports', async ({ page }) => {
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

test('the library checks and builds editable source with precomputed local navigation', async ({
  page,
}) => {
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

test('a changed playground draft gets live hovers after reload without a manual check', async ({
  page,
}) => {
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

test('the inline counter budget and block history laws run in browser Lean', async ({ page }) => {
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
