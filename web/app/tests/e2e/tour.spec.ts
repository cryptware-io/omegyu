import { test, expect } from '@playwright/test';
import catalog from '../../src/generated/index.json' with { type: 'json' };
import sources from '../../src/generated/sources.json' with { type: 'json' };
import trace from '../../src/generated/trace.json' with { type: 'json' };

test('the CPU seats each wafer in order and yields to scrolling during assembly', async ({
  page,
}) => {
  await page.route('**/runtime/*.bin', (r) => r.abort());
  await page.emulateMedia({ reducedMotion: 'no-preference' });
  // Freeze the compositor timeline before hydration to sample identical
  // frames even when the machine takes over a second to load the editor.
  await page.addInitScript(() => {
    document.addEventListener('DOMContentLoaded', () => {
      const style = document.createElement('style');
      style.textContent = '.proof-stack * { animation-play-state: paused !important }';
      document.head.append(style);
    });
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
  const open = [282, 235, 188, 141, 94, 47],
    closed = [90, 75, 60, 45, 30, 15];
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
  expect([...landed]).toEqual([0, 1, 2, 3, 4, 5, 6]);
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
    await page.route('**/runtime/*.bin', (r) => r.abort());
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
        return Array.from({ length: 6 }, (_, i) =>
          Math.round((base.f - pose('[data-plate="' + i + '"]').f) / base.a),
        );
      });
    const packed = [90, 75, 60, 45, 30, 15];
    if (width === 390) {
      expect(await diagram.evaluate((el) => el.getAnimations({ subtree: true }).length)).toBe(0);
      expect(await heights()).toEqual(packed);
    } else await expect.poll(heights).toEqual(packed);
    let ground: number | undefined;
    for (const i of [5, 0, 4, 1, 3, 2]) {
      await page.evaluate(() => window.scrollTo({ top: 0, behavior: 'instant' }));
      await expect.poll(heights).toEqual(packed);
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
      const lit = diagram.locator('.wafer[data-selected="true"] .layer');
      await expect(lit).toHaveAttribute('data-plate', String(i));
      await expect(lit.locator('.glint')).not.toHaveCSS('opacity', '0');
      await page.mouse.move(0, 0);
      await expect(lit).toHaveAttribute('data-plate', '0');
      await expect(lit.locator('.glint')).toHaveCSS('opacity', '0');
      await page.mouse.click(hit.x, hit.y);
      await expect(page.locator('#stage-' + i + ' h2')).toBeInViewport();
      await expect(buttons.nth(i)).toHaveAttribute('aria-pressed', 'true');
      await expect(diagram).toHaveAttribute('data-stages', '');
      await expect.poll(() => page.evaluate(() => Math.round(scrollY))).toBeGreaterThan(0);
      await expect.poll(async () => (await heights())[5]).toBeGreaterThan(40);
      // Finish the native smooth scroll before starting the return trip.
      await page.evaluate(async () => {
        let prev = scrollY;
        let settled = 0;
        while (settled < 4) {
          await new Promise((r) => requestAnimationFrame(r));
          settled = prev === scrollY ? settled + 1 : 0;
          prev = scrollY;
        }
      });
      const y = await socket.evaluate((el) => (el as SVGGraphicsElement).getScreenCTM()!.f);
      if (ground === undefined) ground = y;
      expect(y).toBeCloseTo(ground, 0);
    }
  });

  test(
    'the proof walkthrough follows scrolling and links every law directory at ' + width,
    async ({ page, request }) => {
      await page.setViewportSize({ width, height: 844 });
      await page.emulateMedia({ reducedMotion: width === 390 ? 'reduce' : 'no-preference' });
      await page.route('**/runtime/*.bin', (r) => r.abort());
      await page.goto('/');
      await expect(page.locator('.hero h1')).toContainText('and gas bounds.');
      const names = Object.keys(await (await request.get(catalog.index)).json());
      const buttons = page.locator('.stack-map button');
      const steps = page.locator('.proof-step');
      await expect(steps).toHaveCount(6);
      await page.evaluate(() => document.fonts.ready);
      for (let i = 0; i < 6; i++) {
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
  await page.route('**/runtime/*.bin', (r) => r.abort());
  await page.goto('/');
  const example = page.locator('.tour-example');
  const files = [
    'Counter.lean',
    'Counter.ir.txt',
    'Counter.optimized.txt',
    'Counter.assembly.txt',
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
  await expect(example.nth(4)).toContainText('0x' + write.bytes);
  for (const tx of [trace.first, trace.again]) {
    await expect(example.nth(5)).toContainText(tx.used.toLocaleString('en-US'));
  }
});

test('the EVM proof and the official Prague fixtures have separate links', async ({ page }) => {
  await page.route('**/runtime/*.bin', (r) => r.abort());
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
  await page.route('**/runtime/*.bin', (r) => r.abort());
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
  await page.route('**/runtime/*.bin', (r) => r.abort());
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
  await page.reload();
  await expect(root).toHaveCSS('color-scheme', 'light');
  await expect(github).toBeVisible();
  await page.getByRole('button', { name: 'Switch color theme' }).click();
  await expect(root).toHaveCSS('color-scheme', 'dark');
});
