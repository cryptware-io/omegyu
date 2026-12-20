import { test, expect } from './ui';
import catalog from '../../src/generated/index.json' with { type: 'json' };
import sources from '../../src/generated/counter.json' with { type: 'json' };
import trace from '../../src/generated/trace.json' with { type: 'json' };

test('the CPU seats each wafer in order and yields to scrolling during assembly', async ({
  page,
}) => {
  await page.emulateMedia({ reducedMotion: 'no-preference' });
  // The server renders the stack. Its shortest animation can finish before
  // DOMContentLoaded, so pause the timeline before the browser parses it.
  await page.addInitScript(() => {
    const pause = new CSSStyleSheet();
    pause.replaceSync('.proof-stack * { animation-play-state: paused !important }');
    document.adoptedStyleSheets.push(pause);
  });
  await page.goto('/');
  await page.locator('.cm-content').first().waitFor({ state: 'attached' });
  await page.evaluate(() => document.fonts.ready);
  const diagram = page.locator('.proof-stack');
  const result = await diagram.evaluate((figure) => {
    const socket = figure.querySelector<SVGSVGElement>('.board')!;
    const wafers = Array.from(figure.querySelectorAll<SVGSVGElement>('.wafer')).toReversed();
    const animations = figure.getAnimations({ subtree: true });
    const sample = (ms: number) => {
      for (const animation of animations) animation.currentTime = ms;
      const base = socket.getScreenCTM()!;
      return {
        ground: base.f,
        heights: wafers.map((el) => Math.round((base.f - el.getScreenCTM()!.f) / base.a)),
      };
    };
    const frames = Array.from({ length: 51 }, (_, i) => sample(i * 20));
    const last = Math.max(...animations.map((a) => Number(a.effect!.getComputedTiming().endTime)));
    sample(450);
    window.scrollTo({ top: innerHeight * 0.6, behavior: 'instant' });
    return { frames, last };
  });
  const open = [287, 246, 205, 164, 123, 82, 41],
    closed = [105, 90, 75, 60, 45, 30, 15];
  expect(result.last).toBeLessThanOrEqual(1001);
  expect(result.frames[0]!.heights).toEqual(open);
  expect(result.frames.at(-1)!.heights).toEqual(closed);
  const landed = new Set<number>();
  for (const { ground, heights } of result.frames) {
    expect(ground).toBe(result.frames[0]!.ground);
    let count = 0;
    for (const [i, h] of heights.entries()) {
      expect(h - (heights[i + 1] ?? 0)).toBeGreaterThanOrEqual(15);
      if (h === closed[i]) count++;
    }
    landed.add(count);
  }
  expect([...landed]).toEqual([0, 1, 2, 3, 4, 5, 6, 7]);
  await expect(diagram).toHaveAttribute('data-stages', '');
  expect(await diagram.evaluate((el) => el.querySelector('.wafer')!.getAnimations().length)).toBe(
    0,
  );
  await page.evaluate(() => window.scrollTo({ top: 0, behavior: 'instant' }));
  await expect(diagram).not.toHaveAttribute('data-stages', '');
  expect(await diagram.evaluate((el) => el.querySelector('.wafer')!.getAnimations().length)).toBe(
    0,
  );
});

for (const width of [1440, 390]) {
  test('each closed CPU edge scrolls to its own proof section at ' + width, async ({ page }) => {
    await page.setViewportSize({ width, height: 844 });
    await page.emulateMedia({ reducedMotion: width === 390 ? 'reduce' : 'no-preference' });
    await page.goto('/');
    await page.locator('.cm-content').first().waitFor({ state: 'attached' });
    await page.evaluate(() => document.fonts.ready);
    await page.locator('.setup-notice[data-phase="failed"] button').click();
    const diagram = page.locator('.proof-stack');
    const buttons = diagram.locator('.stack-map button');
    const socket = diagram.locator('.chip-package');
    const heights = () =>
      diagram.evaluate((el) => {
        const pose = (s: string) => el.querySelector<SVGGElement>(s)!.getScreenCTM()!;
        const base = pose('.chip-package');
        return Array.from({ length: 7 }, (_, i) =>
          Math.round((base.f - pose('[data-plate="' + i + '"]').f) / base.a),
        );
      });
    const packed = [105, 90, 75, 60, 45, 30, 15];
    if (width === 390) {
      expect(await diagram.evaluate((el) => el.getAnimations({ subtree: true }).length)).toBe(0);
      expect(await heights()).toEqual(packed);
    } else await expect.poll(heights).toEqual(packed);
    let ground: number | undefined;
    for (const i of [6, 0, 5, 1, 4, 2, 3]) {
      await page.mouse.move(0, 0);
      await page.evaluate(() => window.scrollTo({ top: 0, behavior: 'instant' }));
      await expect.poll(heights).toEqual(packed);
      const lit = diagram.locator('.wafer[data-selected="true"] .layer');
      await expect(lit).toHaveCount(0);
      await expect(diagram.getByRole('button', { pressed: true })).toHaveCount(0);
      // Hit a visible edge on the projected wafer, alternating left and right.
      const hit = await diagram.locator('[data-plate="' + i + '"]').evaluate((plate, index) => {
        const { x, y } = new DOMPoint(index % 2 ? 96 : 296, 41).matrixTransform(
          (plate as SVGGraphicsElement).getScreenCTM()!,
        );
        return {
          x,
          y,
          edge: document
            .elementFromPoint(x, y)
            ?.closest('[data-plate]')
            ?.getAttribute('data-plate'),
        };
      }, i);
      expect(hit.edge).toBe(String(i));
      await page.mouse.move(hit.x, hit.y);
      await expect(buttons.nth(i)).toHaveCSS('opacity', '1');
      await expect(lit).toHaveAttribute('data-plate', String(i));
      await expect(lit.locator('.edge-light')).toHaveCSS('opacity', '0.96');
      await page.mouse.move(0, 0);
      await expect(lit).toHaveCount(0);
      await page.mouse.click(hit.x, hit.y);
      await expect(page.locator('#stage-' + i + ' h2')).toBeInViewport();
      await expect(buttons.nth(i)).toHaveAttribute('aria-pressed', 'true');
      await expect(diagram).toHaveAttribute('data-stages', '');
      await expect.poll(() => page.evaluate(() => Math.round(scrollY))).toBeGreaterThan(0);
      await expect.poll(async () => (await heights())[6]).toBeGreaterThan(40);
      // The camera keeps easing after the browser finishes scrolling.
      // Measure the socket only once both have stopped moving.
      const y = await socket.evaluate(async (el) => {
        const position = () => (el as SVGGraphicsElement).getScreenCTM()!.f;
        let top = scrollY;
        let socketY = position();
        let settled = 0;
        while (settled < 4) {
          await new Promise((r) => requestAnimationFrame(r));
          const next = position();
          settled = top === scrollY && socketY === next ? settled + 1 : 0;
          top = scrollY;
          socketY = next;
        }
        return socketY;
      });
      if (ground === undefined) ground = y;
      expect(y).toBeCloseTo(ground, 0);
    }
  });

  test(
    'the proof walkthrough follows scrolling and links every law directory at ' + width,
    async ({ page, request }) => {
      await page.setViewportSize({ width, height: 844 });
      await page.emulateMedia({ reducedMotion: width === 390 ? 'reduce' : 'no-preference' });
      await page.goto('/');
      await expect(page.locator('.hero h1')).toContainText('and gas bounds.');
      const names = Object.keys(await (await request.get(catalog.index)).json());
      const buttons = page.locator('.stack-map button');
      const steps = page.locator('.proof-step');
      await expect(steps).toHaveCount(7);
      await page.evaluate(() => document.fonts.ready);
      for (let i = 0; i < 7; i++) {
        const step = steps.nth(i);
        const folder = await step.locator('.law-path').first().getAttribute('href');
        const key = new URL(folder!, page.url()).searchParams.get('folder');
        expect(names.some((name) => name.startsWith(key + '.'))).toBe(true);
        await step.evaluate((el) => {
          const figure = document.querySelector('.proof-stack')!;
          const top = innerWidth > 745 ? 0 : figure.getBoundingClientRect().height;
          const r = el.getBoundingClientRect();
          scrollBy(0, r.y + r.height / 2 - (top + innerHeight) / 2);
        });
        await expect(buttons.nth(i)).toHaveAttribute('aria-pressed', 'true');
        await expect(step.locator('h2')).toBeInViewport();
        await expect(buttons.nth(i)).toBeInViewport();
      }
      expect(await page.evaluate(() => document.body.scrollWidth)).toBe(width);
      await steps.last().getByText('Read theorem').click();
      await expect(page.locator('.selected-line')).toContainText(
        'theorem Checked.deploy_calls_sound',
      );
    },
  );
}

test('the proof stages use the published counter and link each compiler output', async ({
  page,
  request,
}) => {
  await page.goto('/');
  const example = page.locator('.tour-example');
  const files = [
    'Counter.lean',
    'Counter.ir.txt',
    'Counter.optimized.txt',
    'Counter.assembly.txt',
    'Counter.assembly.optimized.txt',
    'Counter.json',
    'Trace.json',
  ];
  await expect(example).toHaveCount(files.length);
  for (const [i, file] of files.entries()) {
    const path = '/sources/' + file;
    await expect(example.nth(i)).toHaveAttribute(
      'href',
      i ? '/artifacts/?file=' + file : '/source/?module=Counter',
    );
    expect((await request.get(path)).ok()).toBe(true);
  }
  const write = trace.first.steps.find((s) => s.op === 'SSTORE')!;
  await expect(page.locator('rect[data-pc]')).toHaveAttribute('data-pc', String(write.pc));
  const runtime = sources.artifact.deployedBytecode.slice(2);
  expect(runtime.slice(2 * write.pc, 2 * write.pc + 2)).toBe(write.bytes);
  await expect(example.nth(2)).toContainText('0x' + trace.first.input);
  const getter = trace.read.steps.at(-1)!;
  expect(getter.op).toBe('RETURN');
  await expect(example.nth(4)).toContainText(`${trace.emittedReturn} -> ${getter.pc}`);
  await expect(example.nth(5)).toContainText('0x' + write.bytes);
  for (const tx of [trace.first, trace.again]) {
    await expect(example.nth(6)).toContainText(tx.used.toLocaleString('en-US'));
  }
});

test('the optimized assembly layer opens both sides of the checked rewrite', async ({ page }) => {
  await page.emulateMedia({ reducedMotion: 'reduce' });
  await page.goto('/');
  await page.locator('.cm-content').first().waitFor({ state: 'attached' });
  const stage = page.getByRole('button', { name: /05 Optimized assembly/ });
  await stage.focus();
  await stage.press('Enter');
  await expect(stage).toHaveAttribute('aria-pressed', 'true');
  const section = page.getByRole('region', { name: 'Optimized assembly', exact: true });
  await expect(section.getByRole('heading')).toBeInViewport();
  await section.getByRole('link', { name: /Inspect the optimized assembly/ }).click();
  const optimized = page.getByRole('textbox', { name: 'Counter.assembly.optimized.txt' });
  await expect(optimized).toBeVisible();
  // CodeMirror renders only visible lines. The jump list covers the whole file.
  const jumps = page.getByLabel('Jump to section');
  await expect(jumps).toContainText(/REVERT.*REVERT.*RETURN/);
  const related = page.getByRole('navigation', { name: 'Related files' });
  await related.getByRole('link', { name: 'Original assembly' }).click();
  const original = page.getByRole('textbox', { name: 'Counter.assembly.txt' });
  await expect(original).toBeVisible();
  await expect(jumps).toContainText(/RETURN.*REVERT.*REVERT/);
  await related.getByRole('link', { name: 'Optimized assembly' }).click();
  await expect(optimized).toBeVisible();
});

test('the EVM proof and the official Prague fixtures have separate links', async ({ page }) => {
  await page.goto('/');
  const execution = page.getByRole('region', { name: 'Execution', exact: true });
  const result = execution.getByRole('link', { name: /Ethereum execution tests/ });
  for (const width of [320, 1360]) {
    await page.setViewportSize({ width, height: 814 });
    await page.getByRole('link', { name: 'EVM interpreter' }).click();
    await expect(page.locator('.stack-map button').last()).toHaveAttribute('aria-pressed', 'true');
    await expect(result).toBeInViewport();
    await expect(execution.locator('h2')).toBeInViewport();
    if (width === 320) {
      const fig = await page.locator('.proof-stack').boundingBox();
      expect((await execution.locator('h2').boundingBox())!.y).toBeGreaterThan(
        fig!.y + fig!.height,
      );
    }
  }
  await execution.getByRole('link', { name: 'formal proof' }).click();
  await expect(page).toHaveURL(/module=Omegyu\.Evm\.Prague\.Execution#L\d+$/);
  await expect(page.locator('.selected-line')).toContainText('theorem transaction');
  await page.goto('/');
  const cases = Object.values(sources.fixtures.cases).reduce((n, count) => n + count, 0);
  await expect(result).toContainText(cases.toLocaleString('en-US') + ' Prague test cases');
  await result.click();
  const fixtures = page.getByRole('region', { name: 'Check against Ethereum fixtures' });
  await expect(fixtures.locator('h2')).toBeInViewport();
  await expect(fixtures.getByRole('link', { name: /official execution tests/ })).toHaveAttribute(
    'href',
    'https://github.com/ethereum/execution-specs/releases/tag/tests%40' + sources.fixtures.release,
  );
  await expect(fixtures).toContainText('ci/prague.sh');
  await expect(fixtures.locator('.counts dd')).toHaveText(
    Object.values(sources.fixtures.cases).map((count) => count.toLocaleString('en-US')),
  );
});

test('the homepage keeps both actions together and jumps to the editable counter', async ({
  page,
}) => {
  await page.goto('/');
  await page.evaluate(() => document.fonts.ready);
  for (const width of [1440, 1024, 760, 390, 320]) {
    await page.setViewportSize({ width, height: 844 });
    const tops = await page
      .locator('.actions a')
      .evaluateAll((links) => links.map((a) => a.getBoundingClientRect().top));
    expect(tops).toHaveLength(2);
    expect(tops[0]).toEqual(tops[1]);
    expect(await page.evaluate(() => document.body.scrollWidth)).toBe(width);
    await expect(page.getByRole('link', { name: 'Jump to example' })).toBeInViewport();
  }
  await page.getByRole('link', { name: 'Jump to example' }).click();
  await expect(page.locator('#counter-title')).toBeInViewport();
  await expect(page.locator('#counter .cm-content')).toContainText('count_reads');
  await expect(
    page.locator('#counter').getByRole('link', { name: 'Run in playground' }),
  ).toHaveAttribute('href', '/playground/?example=Counter');
});

test('dark is the default and the light theme survives navigation and reload', async ({ page }) => {
  await page.goto('/');
  const root = page.locator('html');
  await expect(root).toHaveCSS('color-scheme', 'dark');
  const github = page.getByRole('banner').getByRole('link', { name: /Omegyu on GitHub/ });
  await expect(github).toHaveAttribute('href', 'https://github.com/cryptware-io/omegyu');
  await expect(github).toHaveAttribute('target', '_blank');
  for (const width of [320, 390, 600, 760, 850, 980, 1440]) {
    await page.setViewportSize({ width, height: 840 });
    await expect(github).toBeInViewport({ ratio: 1 });
    await github.click({ trial: true });
    await page.getByRole('button', { name: 'Search documentation and source' }).click();
    await expect(page.getByRole('searchbox')).toBeFocused();
    await page.keyboard.press('Escape');
    expect(await page.evaluate(() => document.body.scrollWidth)).toBe(width);
  }
  await page.getByRole('button', { name: 'Switch color theme' }).click();
  await expect(root).toHaveCSS('color-scheme', 'light');
  await page.getByRole('link', { name: 'Playground', exact: true }).click();
  await expect(page).toHaveURL('/playground/');
  const program = page.getByRole('textbox', { name: 'Program' });
  await expect(program).toBeVisible();
  await expect(root).toHaveCSS('color-scheme', 'light');
  await page.reload();
  await expect(page).toHaveURL('/playground/');
  await expect(program).toBeVisible();
  await expect(root).toHaveCSS('color-scheme', 'light');
  await expect(github).toBeVisible();
  await page.getByRole('button', { name: 'Switch color theme' }).click();
  await expect(root).toHaveCSS('color-scheme', 'dark');
});
