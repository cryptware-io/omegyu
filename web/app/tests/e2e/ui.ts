import { expect, test as base, type Page } from '@playwright/test';

// Navigation, published data and the local EVM work without the compiler.
// Block its archives in every tab, including definition links and popups.
export const test = base.extend({
  context: async ({ context }, run) => {
    await context.route('**/runtime/*.bin', (route) => route.abort());
    await run(context);
  },
});
export { expect, type Page };

export async function checkGuideWidths(page: Page, widths: number[], height: number) {
  // Measure the interactive guide after its static code previews have been replaced.
  await expect(page.locator('article .inline-editor .editor > pre')).toHaveCount(0);
  for (const width of widths) {
    await page.setViewportSize({ width, height });
    const content = await page.evaluate(async () => {
      await document.fonts.ready;
      return Math.max(document.body.scrollWidth, document.documentElement.scrollWidth);
    });
    expect(content).toBe(width);
  }
}
