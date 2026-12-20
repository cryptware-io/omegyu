import { index, route, type RouteConfig } from '@react-router/dev/routes';
export default [
  index('home.tsx'),
  route('docs/first-contract?', 'start.tsx'),
  route('docs/:slug', 'docs.tsx'),
  route('playground', 'playground.tsx'),
  route('artifacts', 'files.tsx'),
  route('source', 'source.tsx'),
  route('*', 'missing.tsx'),
] satisfies RouteConfig;
