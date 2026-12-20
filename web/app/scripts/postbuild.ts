import { copyFileSync, existsSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { absolute, markdownPath, sitePages } from '../src/content/site.ts';
import { agentIndex, markdown } from './content/markdown.ts';

const root = 'build/client';
for (const notice of ['LICENSE', 'COPYRIGHT']) {
  copyFileSync(join('../..', notice), join(root, notice + '.txt'));
}
function publish(path: string, text: string) {
  writeFileSync(join(root, path), text + '\n');
}

const pages = sitePages.map((page) => {
  const { path } = page;
  const html = readFileSync(join(root, path, 'index.html'), 'utf8');
  if (!html.includes('<main') || html.includes('Page not found'))
    throw new Error('Prerender failed for ' + path);
  const body = markdown(page, html);
  publish(markdownPath(page), body);
  return body;
});
publish('llms.txt', agentIndex());
publish('llms-full.txt', pages.join('\n\n---\n\n'));
publish('robots.txt', 'User-agent: *\nAllow: /\n\nSitemap: ' + absolute('/sitemap.xml'));
publish(
  'sitemap.xml',
  [
    '<?xml version="1.0" encoding="UTF-8"?>',
    '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">',
    ...sitePages.map(({ path }) => '  <url><loc>' + absolute(path) + '</loc></url>'),
    '</urlset>',
  ].join('\n'),
);
copyFileSync(join(root, '404/index.html'), join(root, '404.html'));
rmSync(join(root, '404'), { recursive: true });
rmSync(join(root, '__spa-fallback.html'), { force: true });
const assets = JSON.parse(readFileSync('src/generated/checker.json', 'utf8'));
const catalog = JSON.parse(readFileSync('src/generated/index.json', 'utf8'));
for (const file of [
  '_headers',
  'omegyu.png',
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
