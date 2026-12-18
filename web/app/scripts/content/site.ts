import { chapters, chapterPath } from '../../src/content/routes.ts';

export const siteRoutes = () =>
  [
    '/',
    '/playground/',
    '/source/',
    '/artifacts/',
    ...chapters.map(({ slug }) => chapterPath(slug)),
  ].map((path) => ({ path }));
