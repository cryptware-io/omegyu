import { createReadStream, statSync } from 'node:fs';
import { createServer } from 'node:http';
import { extname, resolve, sep } from 'node:path';
import { parseArgs } from 'node:util';

const { positionals, values } = parseArgs({
  allowPositionals: true,
  options: { port: { type: 'string', default: '4321' } },
});
const root = resolve(positionals[0] ?? 'build/client');
const types: Record<string, string> = {
  '.md': 'text/markdown; charset=utf-8',
  '.txt': 'text/plain; charset=utf-8',
  '.xml': 'application/xml; charset=utf-8',
  '.png': 'image/png',
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript',
  '.wasm': 'application/wasm',
  '.css': 'text/css',
  '.svg': 'image/svg+xml',
  '.woff2': 'font/woff2',
  '.json': 'application/json',
  '.sol': 'text/plain; charset=utf-8',
  '.lean': 'text/plain; charset=utf-8',
};
createServer((req, res) => {
  let path: string;
  try {
    path = decodeURIComponent(new URL(req.url ?? '/', 'http://localhost').pathname);
  } catch {
    res.writeHead(400).end();
    return;
  }
  const file = resolve(root, '.' + path);
  if (path.includes('\0') || !(file === root || file.startsWith(root + sep))) {
    res.writeHead(400).end();
    return;
  }
  const entry = statSync(file, { throwIfNoEntry: false });
  const candidate = entry?.isDirectory() ? resolve(file, 'index.html') : file;
  const exists = statSync(candidate, { throwIfNoEntry: false })?.isFile();
  const target = exists ? candidate : resolve(root, '404.html');
  res.writeHead(exists ? 200 : 404, {
    'Content-Type': types[extname(target)] ?? 'application/octet-stream',
    'Cross-Origin-Opener-Policy': 'same-origin',
    'Cross-Origin-Embedder-Policy': 'require-corp',
  });
  if (req.method === 'HEAD') {
    res.end();
    return;
  }
  const stream = createReadStream(target);
  stream.on('error', () => res.destroy());
  res.on('close', () => stream.destroy());
  stream.pipe(res);
}).listen(Number(values.port), '127.0.0.1', () =>
  console.log('Serving http://127.0.0.1:' + values.port),
);
