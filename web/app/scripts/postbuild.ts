import { copyFileSync, existsSync, readFileSync, rmSync } from 'node:fs';
import { join } from 'node:path';
import { siteRoutes } from './content/site.ts';

const root = 'build/client';
for (const notice of ['LICENSE', 'COPYRIGHT']) {
  copyFileSync(join('../..', notice), join(root, notice + '.txt'));
}
for (const { path } of siteRoutes()) {
  const html = readFileSync(join(root, path, 'index.html'), 'utf8');
  if (!html.includes('<main') || html.includes('Page not found'))
    throw new Error('Prerender failed for ' + path);
}
copyFileSync(join(root, '404/index.html'), join(root, '404.html'));
rmSync(join(root, '404'), { recursive: true });
rmSync(join(root, '__spa-fallback.html'), { force: true });
const assets = JSON.parse(readFileSync('src/generated/checker.json', 'utf8'));
const catalog = JSON.parse(readFileSync('src/generated/index.json', 'utf8'));
for (const file of [
  '_headers',
  'runtime/app.js',
  'runtime/imports.txt',
  'sources/Counter.json',
  'sources/Trace.json',
  catalog.index,
  assets.worker,
  assets.glue,
  ...assets.core,
  ...assets.library,
  ...assets.binary,
]) {
  if (!existsSync(join(root, file))) throw new Error('Missing ' + file);
}
