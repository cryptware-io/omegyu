import { defineConfig, devices } from '@playwright/test';
import { workerCount } from './scripts/content/work.ts';

/** The port of the static server that the tests run against. */
const PORT = Number(process.env.PLAYWRIGHT_PORT ?? 4321);
// Only Chromium runs the full Lean compiler. Reserve space for the decoded
// library, the WebAssembly heap and a second tab in the sharing tests.
const slots = workerCount();
const compilers = Math.max(1, Math.min(4, Math.floor(slots / 4)));
const webkitEgl = process.env.OMEGYU_WEBKIT_EGL;

/** Use the same isolation headers as the deployed static site. */
export default defineConfig({
  testDir: 'tests/e2e',
  workers: Math.min(slots, compilers + 2),
  forbidOnly: true,
  retries: 0,
  reporter: [['list']],
  outputDir: 'test-results',
  timeout: 60_000,
  expect: { timeout: 15_000 },
  use: {
    baseURL: `http://127.0.0.1:${PORT}`,
    trace: 'retain-on-failure',
  },
  webServer: {
    command: `node scripts/serve.ts build/client --port ${PORT}`,
    url: `http://127.0.0.1:${PORT}/`,
    reuseExistingServer: false,
    timeout: 30_000,
  },
  projects: [
    {
      name: 'chromium',
      fullyParallel: true,
      workers: compilers,
      use: {
        ...devices['Desktop Chrome'],
        launchOptions: process.env.CHROMIUM_EXECUTABLE
          ? { executablePath: process.env.CHROMIUM_EXECUTABLE }
          : {},
      },
    },
    { name: 'firefox', workers: 1, use: { ...devices['Desktop Firefox'] } },
    {
      name: 'webkit',
      workers: 1,
      use: {
        ...devices['Desktop Safari'],
        launchOptions: webkitEgl
          ? { env: { ...process.env, __EGL_VENDOR_LIBRARY_DIRS: webkitEgl } }
          : {},
      },
    },
  ],
});
