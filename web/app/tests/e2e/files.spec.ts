import { test, expect, type Page } from './ui';
import catalog from '../../src/generated/index.json' with { type: 'json' };
import modules from '../../src/generated/modules.json' with { type: 'json' };

async function jumpToSection(page: Page, label: string) {
  const jump = page.getByLabel('Jump to section');
  const line = await jump.locator('option').filter({ hasText: label }).getAttribute('value');
  if (!line) throw new Error(`Missing line for ${label}`);
  await jump.selectOption(line);
}

test('the Library renders Counter before search and fetches only the selected module', async ({
  page,
}) => {
  const paths: string[] = [];
  page.on('request', (request) => paths.push(new URL(request.url()).pathname));
  await page.goto('/source/');
  await expect(page.getByRole('textbox', { name: 'Program' })).toContainText('namespace Counter');
  await expect(page.locator('.build-result')).toContainText('Runtime Keccak-256');
  expect(paths.filter((p) => p.endsWith('.lean'))).toEqual([]);
  expect(paths).not.toContain(catalog.index);
  await page.keyboard.press('Control+k');
  const search = page.getByRole('searchbox', { name: 'Search pages' });
  await search.fill('deploy_calls_sound');
  await expect(page.locator('.results a').first()).toContainText('Sound.History');
  await search.fill('theorem');
  await search.fill('Checked.deploy_calls_sound');
  const first = page.locator('.results a').first();
  await expect(first).toHaveAttribute('href', /Sound\.History#L\d+$/);
  await first.click();
  await expect(page.locator('.selected-line')).toContainText('theorem Checked.deploy_calls_sound');
  expect(paths.filter((p) => p.endsWith('.lean'))).toEqual([
    modules['Omegyu.Compile.Law.Sound.History'],
  ]);
  expect(paths.filter((p) => p === catalog.index)).toHaveLength(1);
});

test('default files are readable before the app loads', async ({ page }) => {
  await page.route('**/assets/*.js', (route) => route.abort());
  for (const [path, content] of [
    ['/source/', 'namespace Counter'],
    ['/artifacts/', 'branch'],
    ['/playground/', 'theorem count_reads'],
  ] as const) {
    await page.goto(path);
    const preview = page.locator('main .editor pre');
    await expect(preview).toBeInViewport();
    await expect(preview).toContainText(content);
  }
});

test('artifact browser follows Counter, preserves links and searches trace instructions', async ({
  page,
}) => {
  await page.goto('/');
  await page.locator('.tour-example').nth(2).click();
  const view = page.getByRole('textbox', { name: 'Counter.optimized.txt' });
  await expect(view).toHaveAttribute('aria-readonly', 'true');
  await expect(view.locator('.file-op').first()).toHaveText('branch');
  await page.getByRole('button', { name: 'Compact' }).click();
  await expect(view).toContainText('Omegyu.Ir.Code.branch');
  const gutter = page.locator('.cm-lineNumbers .cm-gutterElement');
  await gutter.filter({ hasText: /^3$/ }).click();
  await gutter.filter({ hasText: /^6$/ }).click({ modifiers: ['Shift'] });
  await expect(page).toHaveURL(/Counter.optimized.txt#L3-L6$/);
  await page.reload();
  await expect(view.locator('.selected-line')).toHaveCount(4);
  await view.locator('.selected-line').first().click();
  await expect(view.locator('.selected-line')).toHaveCount(0);
  await page.getByRole('link', { name: /Execution trace/ }).click();
  await jumpToSection(page, 'First increment');
  await expect(page.locator('.selected-line')).toContainText('"first"');
  await page.getByRole('button', { name: 'Find', exact: true }).click();
  await page.locator('.cm-search input[name=search]').pressSequentially('SSTORE');
  await page.keyboard.press('Enter');
  await expect(page.locator('.cm-searchMatch').first()).toBeInViewport();
  await expect(page.locator('a[download]')).toHaveAttribute('href', '/sources/Trace.json');
});

test('artifact browser navigates Solidity source, imports and builds on a phone', async ({
  page,
}) => {
  await page.setViewportSize({ width: 320, height: 800 });
  await page.goto('/docs/solidity/');
  await page.getByRole('link', { name: 'Escrow.sol', exact: true }).click();
  await expect(page.locator('.file-kw').first()).toHaveText('pragma');
  const nav = page.getByRole('navigation', { name: 'Related files' });
  await nav.getByText('Settlement.sol').click();
  await expect(page.locator('h1')).toHaveText('Settlement.sol');
  await page.getByRole('button', { name: /Browse files/ }).click();
  await page.getByLabel('Filter files').fill('vault');
  await page.getByRole('link', { name: 'Vault.sol', exact: true }).click();
  await expect(page.getByLabel('Filter files')).toBeHidden();
  await nav.getByText('Math.sol').click();
  await expect(nav.getByText('SafeCast.sol')).toBeVisible();
  await page.keyboard.press('Control+k');
  await page.getByRole('dialog').getByRole('searchbox').fill('Vault.sol.json');
  await page.keyboard.press('Enter');
  await expect(page.getByRole('textbox', { name: 'Vault.sol.json' })).toContainText('"abi"');
  await nav.getByText('Lean build').click();
  const vault = page.getByRole('textbox', { name: 'Vault.json', exact: true });
  await expect(vault).toBeVisible();
  await jumpToSection(page, 'contractName');
  await expect(vault.locator('.selected-line')).toContainText('"contractName": "Vault"');
  expect(await page.evaluate(() => document.body.scrollWidth)).toBe(320);
  await page.goto('/artifacts/?file=unknown');
  await expect(page.locator('h1')).toHaveText('File not found');
});

test('shared file tree opens folders, filters paths, and follows links between source and builds', async ({
  page,
}) => {
  await page.setViewportSize({ width: 1024, height: 844 });
  await page.goto('/source/?folder=Omegyu.Compile.Law.Sound');
  const tree = page.getByRole('navigation', { name: 'File explorer' });
  const search = tree.getByRole('searchbox');
  const current = tree.locator('a[aria-current]');
  await expect(current).toHaveCount(1);
  await expect(current).toBeInViewport();
  await expect(
    tree.locator('details[open] > summary').getByText('Sound', { exact: true }),
  ).toBeVisible();
  await expect(page.getByRole('textbox', { name: 'Program' })).toBeVisible();
  await search.fill('Omegyu/Compile/Law/Sound/History');
  await tree.getByText('History.lean', { exact: true }).click();
  await expect(page.locator('h1')).toHaveText('History.lean');
  await expect(current).toHaveText('History.lean');
  const pane = tree.locator('.file-scroll');
  expect(await pane.evaluate((p) => p.scrollWidth <= p.clientWidth)).toBe(true);
  await search.fill('Examples.Assets.Escrow');
  await tree.getByText('Escrow.lean', { exact: true }).click();
  const related = page.getByRole('navigation', { name: 'Related files' });
  await related.getByText('Escrow.json').click();
  await expect(current).toHaveText('Escrow.json');
  await expect(page.getByRole('textbox', { name: 'Escrow.json' })).toBeVisible();
  await tree.getByText('Solidity', { exact: true }).click();
  await tree.getByText('Escrow.sol', { exact: true }).click();
  await expect(current).toHaveText('Escrow.sol');
  await related.getByText('Escrow.lean').click();
  await expect(current).toHaveText('Escrow.lean');
  await page.setViewportSize({ width: 320, height: 720 });
  await page.getByRole('button', { name: 'Browse files' }).click();
  await expect(current).toBeInViewport();
  await search.fill('counter.lean');
  await tree.getByText('Counter.lean', { exact: true }).first().click();
  await expect(search).toBeHidden();
  await expect(page.locator('h1')).toHaveText('Counter.lean');
  expect(await page.evaluate(() => document.body.scrollWidth)).toBe(320);
});
