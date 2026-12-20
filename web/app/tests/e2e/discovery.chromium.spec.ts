import { existsSync } from 'node:fs';
import { join } from 'node:path';
import { parse } from 'node-html-parser';
import { test, expect } from './ui';
import { chapters, chapterPath, exercises } from '../../src/content/routes';
import modules from '../../src/generated/modules.json' with { type: 'json' };
import files from '../../src/generated/files.json' with { type: 'json' };

const origin = 'https://omegyu.cryptware.io';

for (const [connection, preload] of [
  [{ effectiveType: '4g', saveData: false }, true],
  [{ effectiveType: '4g', saveData: true }, false],
  [{ effectiveType: '2g', saveData: false }, false],
] as const) {
  const mode = connection.saveData ? 'Data Saver' : connection.effectiveType;
  test('homepage navigation requests on ' + mode, async ({ page, request }) => {
    // Read the current build's URLs so chunk names can change independently.
    async function preloads(path: string) {
      const html = parse(await (await request.get(path)).text());
      return html
        .querySelectorAll('link[rel=modulepreload]')
        .map((link) => link.getAttribute('href')!);
    }
    const home = await preloads('/');
    const docs = (await preloads('/docs/')).filter((url) => !home.includes(url));
    const reference = (await preloads('/docs/compiler/')).filter(
      (url) => !home.includes(url) && !docs.includes(url),
    );
    expect(docs.length).toBeGreaterThan(0);
    expect(reference.length).toBeGreaterThan(0);

    await page.addInitScript(
      (value) => Object.defineProperty(navigator, 'connection', { value }),
      connection,
    );
    await page.clock.install();
    const fetched = new Set<string>();
    page.on('request', (req) => fetched.add(new URL(req.url()).pathname));
    await page.goto('/');
    await page.locator('.cm-content').first().waitFor({ state: 'attached' });
    await page.clock.fastForward(1000);
    const requested = (url: string) => fetched.has(url);
    if (preload) await expect.poll(() => docs.filter(requested)).toEqual(docs);
    else expect(docs.filter(requested)).toEqual([]);
    expect(reference.filter(requested)).toEqual([]);
  });
}

test('agent pages preserve the published listings, headings, and file links', async ({
  request,
}) => {
  const index = await (await request.get('/llms.txt')).text();
  const bundle = await (await request.get('/llms-full.txt')).text();
  const sitemap = await (await request.get('/sitemap.xml')).text();
  expect(await (await request.get('/robots.txt')).text()).toContain(origin + '/sitemap.xml');
  expect(index).toContain(origin + '/llms-full.txt');
  const routes = [
    '/',
    ...chapters.map((c) => chapterPath(c.slug)),
    '/source/',
    '/artifacts/',
    '/playground/',
  ];
  expect([...sitemap.matchAll(/<loc>(.*?)<\/loc>/g)].map((m) => m[1]).toSorted()).toEqual(
    routes.map((path) => origin + path).toSorted(),
  );

  const sections = new Set<string>();
  for (const path of routes) {
    const url = origin + path;
    const html = parse(await (await request.get(path)).text(), {
      blockTextElements: { script: true, style: true },
    });
    const head = html.querySelector('head')!;
    const metadata = (name: string) =>
      head
        .querySelector('meta[property="' + name + '"],meta[name="' + name + '"]')
        ?.getAttribute('content');
    expect(head.querySelectorAll('title')).toHaveLength(1);
    expect(head.querySelector('link[rel=canonical]')?.getAttribute('href')).toBe(url);
    expect(head.querySelector('link[rel=describedby]')?.getAttribute('href')).toBe(
      origin + '/llms.txt',
    );
    const md = url + 'index.md';
    expect(index).toContain('](' + md + ')');
    expect(
      head.querySelector('link[rel=alternate][type="text/markdown"]')?.getAttribute('href'),
    ).toBe(md);
    expect(JSON.parse(head.querySelector('script[type="application/ld+json"]')!.text).url).toBe(
      url,
    );
    expect(metadata('description')).toBeTruthy();
    expect(metadata('og:url')).toBe(url);
    expect(metadata('og:title')).toBe(head.querySelector('title')!.text);
    expect(metadata('og:description')).toBe(metadata('description'));
    expect(metadata('og:image')).toBe(origin + '/omegyu.png');
    expect(metadata('twitter:card')).toBe('summary_large_image');

    const response = await request.get(path + 'index.md');
    expect(response.headers()['content-type']).toContain('text/markdown');
    const body = await response.text();
    expect(bundle).toContain(body.trimEnd());
    expect(body).not.toMatch(/<\/?(?:span|pre|code|button)\b/);
    for (const heading of html.querySelectorAll('main h2[id], main h3[id]')) {
      expect(body).toContain((heading.tagName === 'H2' ? '## ' : '### ') + heading.text);
      sections.add(md + '#' + heading.id);
    }
    for (const pre of html.querySelectorAll('main .workspace pre')) {
      expect(body, path).toContain('\n' + pre.text.trimEnd() + '\n```');
    }
  }

  for (const match of bundle.matchAll(/\]\((https:\/\/omegyu\.cryptware\.io\/[^)]*)\)/g)) {
    const { pathname, hash } = new URL(match[1]!);
    expect(existsSync(join('build/client', pathname)), match[1]).toBe(true);
    if (pathname.endsWith('.md') && hash) expect(sections.has(match[1]!), match[1]).toBe(true);
  }
  for (const [name, path] of Object.entries(modules))
    expect(bundle).toContain('[' + name + '](' + origin + path + ')');
  for (const { name } of files) expect(bundle).toContain('[' + name + '](');
  for (const { id } of exercises) expect(bundle).toContain('/sources/' + id + '.lean)');
  const image = await request.get('/omegyu.png');
  expect(image.headers()['content-type']).toBe('image/png');
  const png = await image.body();
  expect([png.readUInt32BE(16), png.readUInt32BE(20)]).toEqual([1200, 630]);
  const missing = await request.get('/unknown-page/');
  expect(missing.status()).toBe(404);
  expect(await missing.text()).toContain('content="noindex"');
});

test('linked contracts search updates the page metadata and Markdown link', async ({ page }) => {
  await page.goto('/');
  await page.locator('.cm-content').first().waitFor({ state: 'attached' });
  await page.keyboard.press('Control+k');
  await page.getByRole('searchbox').fill('linked contracts');
  const path = '/docs/linked-contracts/';
  await expect(page.locator('#option-0')).toHaveAttribute('href', path);
  await page.getByRole('searchbox').press('Enter');
  await expect(page.getByRole('heading', { name: 'Gas across contracts' })).toBeVisible();
  await expect(page.locator('link[rel=canonical]')).toHaveAttribute('href', origin + path);
  await expect(page.locator('meta[property="og:url"]')).toHaveAttribute('content', origin + path);
  const footer = page.getByRole('contentinfo');
  await expect(footer.getByRole('link', { name: 'Markdown' })).toHaveAttribute(
    'href',
    path + 'index.md',
  );
  await expect(footer.getByRole('link', { name: 'Agent index' })).toHaveAttribute(
    'href',
    '/llms.txt',
  );
  for (const width of [1440, 320]) {
    await page.setViewportSize({ width, height: 820 });
    await footer.scrollIntoViewIfNeeded();
    await expect(footer).toBeInViewport();
    await footer.getByRole('link', { name: 'Agent index' }).click({ trial: true });
    expect(await footer.evaluate((node) => node.scrollWidth)).toBeLessThanOrEqual(width);
  }
});
