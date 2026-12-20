import { checkGuideWidths, test, expect, type Page } from './ui';
import trace from '../../src/generated/trace.json' with { type: 'json' };
import deployment from '../../src/generated/deployment.json' with { type: 'json' };

test('the native setup fits a phone and shows the executable in a read-only editor', async ({
  page,
}) => {
  await page.goto('/docs/execution/#run-the-interpreter-locally');
  const article = page.locator('article');
  const example = article.getByRole('textbox', { name: 'Main.lean' });
  await expect(example).toHaveAttribute('aria-readonly', 'true');
  await expect(example.locator('.lean-type').first()).toHaveText('OmegyuNative');
  await expect(example).toContainText('transact Prague.nativeOracle');
  await expect(
    article.getByRole('textbox', { name: 'Terminal' }).filter({ hasText: 'nix flake init' }),
  ).toContainText('nix develop -c lake exe replay');
  for (const width of [1360, 390, 320]) {
    await page.setViewportSize({ width, height: 820 });
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(width);
  }
});

test('Foundry snippets share syntax colors and stay read-only with Vim enabled', async ({
  page,
}) => {
  await page.addInitScript(() => {
    localStorage.setItem('omegyu-vim', 'true');
    Object.defineProperty(navigator, 'clipboard', {
      value: {
        writeText: async (text: string) => {
          document.body.dataset.copied = text;
        },
      },
    });
  });
  await page.goto('/docs/deployment/');
  const article = page.locator('article');
  for (const [file, token, word] of [
    ['Counter.lean', 'lean-kw', 'import'],
    ['Main.lean', 'lean-type', 'Counter'],
    ['Artifacts.sol', 'file-kw', 'function'],
    ['Deploy.s.sol', 'file-kw', 'contract'],
    ['lakefile.toml', 'file-key', 'name'],
    ['Terminal', 'file-kw', '--init'],
  ] as const) {
    const editor = article.getByRole('textbox', { name: file, exact: true }).first();
    await expect(editor).toHaveAttribute('aria-readonly', 'true');
    await expect(editor).toHaveAttribute('contenteditable', 'false');
    await expect(editor.locator('.' + token).first()).toHaveText(word);
  }
  const main = article.getByRole('textbox', { name: 'Main.lean' });
  const before = await main.textContent();
  await main.focus();
  await page.keyboard.type('iChanged');
  await main.press('Control+Enter');
  await expect(main).toHaveText(before!);
  await expect(article.locator('.toolbar, .diagnostics, .build-result, .vim-toggle')).toHaveCount(
    0,
  );
  await article
    .locator('figure')
    .filter({ has: page.getByRole('textbox', { name: 'Main.lean' }) })
    .getByRole('button', { name: 'Copy' })
    .click();
  await expect(page.locator('body')).toHaveAttribute('data-copied', deployment.exporter);
});

test('published builds mount read-only bytecode and ABI editors on demand', async ({ page }) => {
  await page.goto('/docs/first-contract/');
  const build = page.locator('.build-result').first();
  await build.getByText('Published build').click();
  const bytes = build.locator('.byte-data').filter({ hasText: 'Runtime bytecode' });
  await expect(build.locator('.cm-editor')).toHaveCount(0);
  await bytes.locator('summary').click();
  const runtime = bytes.getByRole('textbox', { name: 'Runtime bytecode' });
  await expect(runtime).toHaveAttribute('aria-readonly', 'true');
  await expect(runtime.locator('.file-hex').first()).toBeVisible();
  await bytes.locator('summary').click();
  await expect(bytes.locator('.cm-editor')).toHaveCount(0);
  await build.getByText('ABI', { exact: true }).click();
  await expect(
    build.getByRole('textbox', { name: 'ABI' }).locator('.file-key').first(),
  ).toBeVisible();
});

test('the Foundry guide fits a phone and opens the script that upgrades the proxy', async ({
  page,
}) => {
  await page.goto('/docs/deployment/');
  const article = page.locator('article');
  await expect(article).toContainText('constructor(uint256)');
  await expect(article).toContainText('vm.getCode(path)');
  await expect(article).toContainText('migrateV2');
  await checkGuideWidths(page, [1360, 390, 320], 820);
  await article.getByRole('link', { name: 'Deploy.s.sol', exact: true }).click();
  await expect(page).toHaveURL(/artifacts\/\?file=Deploy\.s\.sol$/);
  await expect(page.locator('h1')).toHaveText('Deploy.s.sol');
  await expect(page.locator('.cm-content')).toContainText('interface ICounter');
});

for (const [path, name] of [
  ['/docs/deployment/', 'Deploy.s.sol'],
  ['/docs/resources/', 'instruction lookup proof'],
] as const) {
  test(`phone links stay in place as the guide loads (${name})`, async ({ page, context }) => {
    const preview = await context.newPage();
    await preview.route('**/assets/*.js', (route) => route.abort());
    const top = async (tab: Page) => {
      await tab.setViewportSize({ width: 320, height: 820 });
      await tab.goto(path);
      const snippets = tab.locator('article .inline-editor .editor > pre');
      if (tab === preview) await expect(snippets.first()).toBeVisible();
      else await expect(snippets).toHaveCount(0);
      return tab.getByRole('link', { name, exact: true }).evaluate(async (a) => {
        await document.fonts.ready;
        return a.getBoundingClientRect().top + window.scrollY;
      });
    };
    const [interactive, initial] = await Promise.all([top(page), top(preview)]);
    expect(Math.abs(initial - interactive)).toBeLessThan(1);
  });
}

test('the Solidity guide links the measured builds and fits a phone', async ({ page, request }) => {
  await page.goto('/');
  await page.getByRole('link', { name: /From Solidity/ }).click();
  await expect(page).toHaveURL(/docs\/from-solidity\/$/);
  await expect(page.locator('article')).toContainText('interface ICounter');
  await expect(page.locator('article')).toContainText('structure API');
  await expect(page.locator('article')).toContainText('count : View U256');
  await page.getByRole('link', { name: 'size and gas', exact: true }).click();
  const response = await request.get('/sources/benchmark.json');
  const { results } = await response.json();
  for (const width of [1220, 970, 390, 320]) {
    await page.setViewportSize({ width, height: 800 });
    const table = page.locator('.comparison table:visible');
    await expect(table.first()).toContainText('Escrow');
    const content = (await table.allTextContents()).join(' ');
    for (const { name, omegyu, solidity } of results) {
      expect(content).toContain(name);
      expect(content).toContain(omegyu.method);
      expect(omegyu.method).toBe(solidity.method);
      expect(content).toContain(omegyu.first.toLocaleString('en-US'));
      expect(content).toContain(solidity.repeat.toLocaleString('en-US'));
    }
    expect(await page.evaluate(() => document.body.scrollWidth)).toBe(width);
  }
  for (const { name } of results) {
    const source = await request.get('/sources/' + name + '.sol');
    expect(await source.text()).toContain('contract ' + name);
  }
});

test('search opens checked sections and source lines from the editor', async ({ page }) => {
  await page.goto('/playground/');
  const editor = page.getByRole('textbox', { name: 'Program' });
  await editor.click();
  await editor.press('Control+k');
  const input = page.getByRole('searchbox', { name: 'Search pages' });
  await input.fill('deploy_calls_sound');
  await expect(page.locator('.results a').first()).toContainText('Sound.History');
  await input.press('ArrowDown');
  await input.press('Enter');
  await expect(page).toHaveURL(/docs\/lifetime\/#fund-creation$/);
  await page.keyboard.press('Meta+k');
  await input.fill('deploy_calls_sound');
  await input.press('Enter');
  const line = page.locator('.line[aria-current]');
  await expect(line).toContainText('theorem Checked.deploy_calls_sound');
  await expect(line).toBeInViewport();
  await page.reload();
  await expect(line).toBeInViewport();
  await page.keyboard.press('Control+k');
  await input.press('Escape');
  await expect(page.getByRole('dialog')).toBeHidden();
});

test('the diagram, price controls and trace use the published counter and quote data', async ({
  page,
}) => {
  await page.goto('/');
  const stack = page.getByRole('figure', { name: 'How the compiler proof fits together' });
  await expect(page.locator('#counter .cm-content').first()).toBeAttached();
  await page.getByRole('button', { name: 'Follow the proof' }).click();
  const source = page.getByRole('region', { name: 'Lean source', exact: true });
  await expect(source.getByRole('heading')).toBeInViewport();
  const execution = stack.getByRole('button', { name: /Execution$/ });
  await execution.click();
  // The caption link changes as the diagram scrolls through the proof.
  const stage = page.getByRole('region', { name: 'Execution', exact: true });
  await expect(stage.getByRole('heading')).toBeInViewport();
  await expect(execution).toHaveAttribute('aria-pressed', 'true');
  const guide = stack.getByRole('link', { name: 'Follow deployment and calls' });
  await expect(guide).toHaveAttribute('href', '/docs/lifetime/');
  await guide.click();
  await expect(page).toHaveURL('/docs/lifetime/');
  await expect(page.locator('h1')).toHaveText('Deployment and calls');
  await page.getByRole('link', { name: 'Gas, memory, and stack', exact: true }).click();
  await page.getByRole('button', { name: '1,024' }).click();
  await expect(page.locator('.quote dd').first()).toContainText(
    trace.quotes[1024]!.gas.toLocaleString('en-US'),
  );
  await page.getByRole('link', { name: 'Pectra execution', exact: true }).click();
  const slider = page.getByLabel('Executed instruction');
  const steps = trace.first.steps;
  const write = steps.findIndex((s) => s.op === 'SSTORE');
  for (let i = steps.findIndex((s) => s.op === 'SLOAD'); i < write; i++)
    await slider.press('ArrowRight');
  await expect(page.locator('.instruction')).toContainText('20,000 gas');
  await page.getByRole('button', { name: 'Next increment' }).click();
  await expect(page.locator('.instruction')).toContainText('2,900 gas');
  await expect(page.locator('.byte-window mark')).toHaveText('55');
  await page.getByRole('link', { name: /Inspect step .* in Trace.json/ }).click();
  await expect(page).toHaveURL(/Trace.json#L[0-9]+$/);
  await expect(page.locator('.selected-line')).toContainText('"op": "SSTORE"');
  await expect(page.locator('.selected-line')).toContainText('"gas": 2900');
});

test('library directories and line ranges preserve the code viewport', async ({ page }) => {
  await page.goto('/source/');
  const files = page.getByRole('navigation', { name: 'File explorer' });
  await expect(page.getByRole('heading', { name: 'Counter.lean' })).toBeVisible();
  for (const dir of ['Omegyu', 'Dsl', 'Deriving']) {
    await files.locator('summary:visible').getByText(dir, { exact: true }).click();
  }
  await page.getByRole('link', { name: /Handlers.lean/ }).click();
  await expect(page.getByRole('heading', { name: 'Handlers.lean' })).toBeVisible();
  const view = page.locator('.source-view');
  const scroller = view.locator('.cm-scroller');
  const gutter = view.locator('.cm-lineNumbers .cm-gutterElement');
  const start = gutter.filter({ hasText: /^40$/ }).first();
  const end = gutter.filter({ hasText: /^35$/ }).first();
  await expect(view.locator('.lean-kw').first()).toBeVisible();
  await scroller.evaluate((x) => {
    x.scrollTop = 740;
  });
  // CodeMirror adjusts the scroll offset as it measures the lines. Let
  // Playwright bring both targets into view before recording the baseline.
  await start.click({ trial: true });
  await end.click({ trial: true });
  const pos = () => scroller.evaluate((x) => x.scrollTop);
  const y = await pos();
  await start.click();
  await expect(page).toHaveURL(/#L40$/);
  await expect(view.locator('.selected-line')).toHaveCount(1);
  expect(await pos()).toEqual(y);
  await end.click({ modifiers: ['Shift'] });
  await expect(page).toHaveURL(/#L35-L40$/);
  await expect(view.locator('.selected-line')).toHaveCount(6);
  expect(await pos()).toEqual(y);
  await page.reload();
  await expect(view.locator('.selected-line').first()).toBeInViewport();
  await page.getByLabel('Line or range').fill('145-150');
  await page.getByRole('button', { name: 'Go', exact: true }).click();
  await expect(page).toHaveURL(/#L145-L150$/);
  await expect(view.locator('.selected-line').first()).toBeInViewport();
  await view.locator('.selected-line').first().click();
  await expect(page).not.toHaveURL(/#L/);
  await expect(view.locator('.selected-line')).toHaveCount(0);
  await page.goto('/source/?module=Omegyu.Std.Finance.AMM');
  await expect(page.locator('.build-result')).toContainText('Runtime Keccak-256');
});

test('chapter controls show overlapping bit ranges and who can settle at expiry', async ({
  page,
}) => {
  await page.setViewportSize({ width: 1360, height: 860 });
  await page.goto('/docs/storage/');
  const link = page
    .getByRole('navigation', { name: 'On this page' })
    .getByRole('link', { name: 'Locate each field' });
  await link.click();
  await expect(link).toHaveAttribute('aria-current', 'location');
  const slot = page.locator('.slot-demo');
  await slot.getByRole('button', { name: '32', exact: true }).click();
  await expect(slot.locator('output')).toContainText('32 bits overlap');
  await slot.getByRole('button', { name: '64', exact: true }).click();
  await expect(slot.locator('output')).toContainText('No overlap');
  // Horizontal arrow keys vary across browsers on a right-to-left slider.
  await slot.getByRole('slider').press('ArrowDown');
  await expect(slot.locator('output')).toContainText('1 bit overlaps');
  await page.setViewportSize({ width: 320, height: 720 });
  await page
    .getByLabel('Chapters', { exact: true })
    .filter({ visible: true })
    .selectOption('solidity');
  await expect(page.locator('h1')).toHaveText('ERC-20 escrow');
  await page
    .getByRole('combobox', { name: 'On this page' })
    .selectOption('separate-terms-from-state');
  await expect(page.locator('#separate-terms-from-state')).toBeInViewport();
  const payment = page.locator('.settlement');
  await expect(payment.locator('output')).toContainText('Bob gets paid');
  await payment.getByRole('button', { name: 'Bob' }).click();
  await expect(payment.locator('output')).toContainText('reverts with NotBuyer()');
  await payment.getByRole('button', { name: '100' }).click();
  await expect(payment.locator('output')).toContainText('Alice gets a refund');
  await payment.getByRole('button', { name: '101' }).click();
  await expect(payment.locator('output')).toContainText('After the deadline');
  expect(await page.evaluate(() => document.body.scrollWidth)).toBe(320);
});

test('chapter inline types use the same readable code style as declarations', async ({ page }) => {
  await page.goto('/docs/data-types/');
  await page.evaluate(() => document.fonts.ready);
  for (const width of [320, 1360]) {
    await page.setViewportSize({ width, height: 800 });
    const styles = await page
      .locator('.chapter-body > section:first-child code')
      .evaluateAll((nodes) =>
        nodes
          .filter((n) => ['U256', 'I128', 'deriving Value'].includes(n.textContent!))
          .map((node) => {
            const style = getComputedStyle(node);
            return [
              style.fontFamily,
              style.fontSize,
              style.color,
              style.backgroundColor,
              style.borderStyle,
              style.verticalAlign,
              node.getClientRects().length,
            ];
          }),
      );
    expect(styles).toHaveLength(3);
    expect(styles[0]).toEqual(styles[2]);
    expect(styles[1]).toEqual(styles[2]);
    expect(styles[0]!.slice(4)).toEqual(['solid', 'baseline', 1]);
    expect(await page.evaluate(() => document.body.scrollWidth)).toBe(width);
  }
});
