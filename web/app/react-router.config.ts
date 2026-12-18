import type { Config } from '@react-router/dev/config';
import { siteRoutes } from './scripts/content/site.ts';
import { NOT_FOUND } from './src/content/routes.ts';

/** Prerender every public route so the site runs on a static host. */
export default {
  appDirectory: 'src',
  buildDirectory: 'build',
  ssr: false,
  prerender: {
    paths: () => [...siteRoutes().map((page) => page.path), NOT_FOUND],
    concurrency: 8,
  },
} satisfies Config;
