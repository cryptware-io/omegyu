import { test, expect } from '@playwright/test';

for (const width of [390, 1280])
  test('the editor and proof controls fit at ' + width, async ({ page }) => {
    await page.setViewportSize({ width, height: 844 });
    await page.goto('/playground/?example=Withdraw');
    const run = page.getByRole('button', { name: /Check/ });
    const editor = page.getByRole('textbox', { name: 'Program', exact: true });
    await expect(editor).toContainText('theorem conservation');
    await editor.press('Control+End');
    await page.keyboard.insertText('-- long input\n'.repeat(90));
    await editor.press('Control+Home');
    const dimensions = await page.locator('.playground').evaluate((el) => ({
      height: el.getBoundingClientRect().height,
      available:
        innerHeight -
        document.querySelector('.site-header')!.getBoundingClientRect().height -
        document.querySelector('.folio')!.getBoundingClientRect().height,
    }));
    expect(dimensions.height).toBeCloseTo(1.5 * dimensions.available, -1);
    await expect(run).toBeInViewport();
    await expect(run).toHaveAttribute('aria-keyshortcuts', 'Control+Enter Meta+Enter');
    await expect(page.locator('output')).toContainText('balance 65');
    expect(await page.evaluate(() => document.body.scrollWidth)).toBe(width);
  });
