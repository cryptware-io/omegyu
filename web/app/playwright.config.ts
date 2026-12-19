import { defineConfig, devices } from '@playwright/test';
import { workerCount } from './scripts/content/work.ts';

/** The port of the static server that the tests run against. */
const PORT = Number(process.env.PLAYWRIGHT_PORT ?? 4321);
const webkitEgl = process.env.OMEGYU_WEBKIT_EGL;
const lean = '**/e2e/lean/**/*.spec.ts';
const uiWorkers = 3;
const crossBrowser = { workers: uiWorkers, testIgnore: [lean, '**/*.chromium.spec.ts'] };
// The CI job reports failures in its log and discards the runner's files.
const trace = process.env.CI ? 'off' : 'retain-on-failure';
// One warm browser can exceed 8 GiB with the library and WebAssembly heap.
// Budget four 2.5 GiB slots per compiler. UI tests share the remaining CPUs.
const slots = workerCount();
const compilers = Math.max(1, Math.min(3, Math.floor(slots / 4)));
const chromium = {
  ...devices['Desktop Chrome'],
  launchOptions: process.env.CHROMIUM_EXECUTABLE
    ? { executablePath: process.env.CHROMIUM_EXECUTABLE }
    : {},
};

/** Use the same isolation headers as the deployed static site. */
export default defineConfig({
  testDir: 'tests/e2e',
  fullyParallel: true,
  workers: slots,
  forbidOnly: true,
  retries: 0,
  reporter: [['list']],
  outputDir: 'test-results',
  timeout: 60_000,
  expect: { timeout: 15_000 },
  use: {
    baseURL: `http://127.0.0.1:${PORT}`,
    trace,
  },
  webServer: {
    command: `node scripts/serve.ts build/client --port ${PORT}`,
    url: `http://127.0.0.1:${PORT}/`,
    reuseExistingServer: false,
    timeout: 30_000,
  },
  projects: [
    {
      name: 'chromium-lean',
      testMatch: lean,
      workers: compilers,
      use: {
        ...chromium,
        // DOM snapshots also record the bodies of all compiler downloads.
        trace: { mode: trace, snapshots: false, screenshots: true },
      },
    },
    { name: 'chromium', workers: uiWorkers, testIgnore: lean, use: chromium },
    { ...crossBrowser, name: 'firefox', use: { ...devices['Desktop Firefox'] } },
    {
      ...crossBrowser,
      name: 'webkit',
      use: {
        ...devices['Desktop Safari'],
        launchOptions: webkitEgl
          ? { env: { ...process.env, __EGL_VENDOR_LIBRARY_DIRS: webkitEgl } }
          : {},
      },
    },
  ],
});
