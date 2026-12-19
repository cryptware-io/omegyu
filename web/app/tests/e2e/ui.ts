import { test as base } from '@playwright/test';

// Navigation, published data and the local EVM work without the compiler.
// Block its archives in every tab, including definition links and popups.
export const test = base.extend({
  context: async ({ context }, run) => {
    await context.route('**/runtime/*.bin', (route) => route.abort());
    await run(context);
  },
});
export { expect, type Page } from '@playwright/test';
