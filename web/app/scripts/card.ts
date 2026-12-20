import { chromium } from '@playwright/test';
import { join } from 'node:path';

// Capture the same SVG geometry, fonts, and colors as the prerendered home page.
// The checked-in PNG lets a static build run without a browser.
const browser = await chromium.launch();
try {
  const page = await browser.newPage({
    viewport: { width: 1200, height: 630 },
    reducedMotion: 'reduce',
  });
  await page.route('**/*', (route) => {
    if (route.request().resourceType() === 'script') return route.abort();
    const { pathname } = new URL(route.request().url());
    return route.fulfill({
      path: join('build/client', pathname === '/' ? 'index.html' : pathname),
    });
  });
  await page.goto('http://localhost/');
  await page.evaluate(() => {
    const brand = document.querySelector('.brand')!;
    const chip = document.querySelector('.proof-stack')!;
    const copy = document.createElement('div');
    copy.innerHTML =
      '<h1>Write EVM contracts<br>in Lean.<br><em>Prove behavior<br>and gas bounds.</em></h1>';
    copy.prepend(brand);
    document.body.className = 'home';
    document.body.replaceChildren(copy, chip);
  });
  await page.addStyleTag({
    content: `
    body { overflow: hidden }
    body > div { position: absolute; left: 70px; top: 127px; z-index: 2 }
    .brand { font: 650 47px var(--display); letter-spacing: -2px; gap: 16px }
    .brand img { width: 54px; height: 54px }
    h1 { margin-top: 52px; font: 580 59px/1.1 var(--display); letter-spacing: -3px }
    em { font-style: normal; color: var(--verm) }
    .proof-stack { position: absolute; max-width: none; width: 780px; height: 750px; left: 502px; top: -112px; mask-image: linear-gradient(to right, transparent 6%, black 20%) }
    .proof-stack :is(figcaption, button) { display: none }
  `,
  });
  await page.evaluate(() => document.fonts.ready);
  await page.screenshot({ path: 'public/omegyu.png' });
} finally {
  await browser.close();
}
