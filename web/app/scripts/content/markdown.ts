import { NodeHtmlMarkdown } from 'node-html-markdown';
import { parse, type HTMLElement } from 'node-html-parser';
import { chapterPath, exercises, playgroundPath } from '../../src/content/routes.ts';
import {
  absolute,
  artifactPath,
  home,
  markdownPath,
  origin,
  pageAt,
  sitePages,
  type SitePage,
} from '../../src/content/site.ts';
import files from '../../src/generated/files.json' with { type: 'json' };
import modules from '../../src/generated/modules.json' with { type: 'json' };
import study from '../../src/generated/vault.json' with { type: 'json' };

const sources: Record<string, string> = modules;
const link = (name: string, path: string) => '[' + name + '](' + absolute(path) + ')';
const grouped = <T>(items: T[], group: (item: T) => string, entry: (item: T) => string) =>
  Object.entries(Object.groupBy(items, group))
    .map(([name, rows]) => '## ' + name + '\n\n' + rows!.map(entry).join('\n'))
    .join('\n\n');

export function agentIndex() {
  return [
    '# Omegyu',
    '> ' + home.summary,
    'Omegyu targets Prague, the execution layer of Pectra. Read the compiler guide for proof assumptions. Follow source links for complete Lean files.',
    grouped(
      sitePages,
      (page) => page.group,
      (page) => '- ' + link(page.title, markdownPath(page)) + ': ' + page.summary,
    ),
    '## Optional',
    '- ' +
      link('Full site in Markdown', '/llms-full.txt') +
      ': All pages and file indexes in one download.\n' +
      '- [GitHub repository](https://github.com/cryptware-io/omegyu): Source, build instructions, and tests.',
  ].join('\n\n');
}

function playground() {
  return grouped(
    exercises,
    (ex) => ('guide' in ex ? 'Contracts and proofs' : 'Small models'),
    (ex) =>
      '- ' +
      link(ex.title, '/sources/' + ex.id + '.lean') +
      ': ' +
      ex.description +
      ' ' +
      link('Run', playgroundPath(ex.id)) +
      ' / ' +
      link('Guide', chapterPath('guide' in ex ? ex.guide : 'proofs') + 'index.md'),
  );
}

function library() {
  return grouped(
    Object.keys(sources).toSorted(),
    (name) => (name.includes('.') ? name.split('.').slice(0, 2).join('.') : 'Top-level modules'),
    (name) => '- ' + link(name, sources[name]!),
  );
}

function artifacts() {
  return grouped(
    files,
    (file) => file.group,
    (file) =>
      '- ' +
      link(file.name, artifactPath(file)) +
      (file.name === file.title ? '' : ': ' + file.title),
  );
}

// Resolve links before removing the browser controls. Keep deep links to the
// interactive examples. Point module and artifact references at the raw files.
function target(href: string, page: SitePage) {
  const url = new URL(href, absolute(page.path));
  if (url.origin !== origin) return url.href;
  const name = url.searchParams.get('module');
  if (name && sources[name]) return absolute(sources[name]) + url.hash;
  const file = files.find((f) => f.name === url.searchParams.get('file'));
  if (file) return absolute(artifactPath(file)) + url.hash;
  const other = pageAt(url.pathname);
  if (other && !url.search && (!url.hash || 'slug' in other)) url.pathname = markdownPath(other);
  return url.href;
}

const converter = new NodeHtmlMarkdown({ bulletMarker: '-', ignore: ['svg', 'button', 'input'] });
const asMarkdown = (el: HTMLElement) => converter.translate(el.outerHTML).replaceAll(' ](', '](');
const blocks = (items: string[]) => items.filter(Boolean).join('\n\n');

function codeBlock(text: string, language: string) {
  const fence = '`'.repeat(
    Math.max(3, ...Array.from(text.matchAll(/`+/g), (m) => m[0].length + 1)),
  );
  return fence + language + '\n' + text.trimEnd() + '\n' + fence;
}

function listing(el: HTMLElement) {
  const text = el.querySelector('pre')!.text;
  const language = el.getAttribute('data-language');
  if (!language) throw new Error('Missing listing language');
  const file = el.querySelector('.file-info span')!.text;
  const source = el.querySelector('.file-info a')?.getAttribute('href');
  return blocks([source ? link(file, source) : file, codeBlock(text, language)]);
}

const text = (n: HTMLElement) => n.structuredText.replace(/\s+/g, ' ').trim();
const row = (cells: string[]) =>
  '| ' + cells.map((cell) => cell.replaceAll('|', '\\|')).join(' | ') + ' |';

function table(rows: string[][]) {
  return [row(rows[0]!), row(rows[0]!.map(() => '---')), ...rows.slice(1).map(row)].join('\n');
}

function dataTable(el: HTMLElement) {
  // A benchmark labels each pair of compiler runs with one shared row header.
  const rows = el
    .querySelectorAll('tr')
    .map((tr) =>
      tr
        .querySelectorAll('th,td')
        .map((cell) => converter.translate(cell.innerHTML.replace('<small>', ' / <small>'))),
    );
  for (const [i, tr] of el.querySelectorAll('tr').entries()) {
    const span = Number(tr.querySelector('th')?.getAttribute('rowspan') ?? 1);
    for (let n = 1; n < span; n++) rows[i + n]!.unshift(rows[i]![0]!);
  }
  return blocks([el.querySelector('caption')?.text ?? '', table(rows)]);
}

function diagram(el: HTMLElement) {
  if (el.classList.contains('vault-prices'))
    return table([
      [
        'Vault method',
        'Local gas',
        'Token method',
        'Token gas',
        'Execution gas ceiling',
        'Stack (words)',
        'Memory (words)',
      ],
      ...study.methods.map((m) =>
        [m.method, m.local, m.child || '-', m.children, m.gas, m.stack, m.memory].map(String),
      ),
    ]);
  // Report the initial state of the interactive figure, including its assumptions.
  el.querySelectorAll(
    '[aria-hidden=true], button:not([aria-pressed=true]), svg, input, .sr',
  ).forEach((n) => n.remove());
  const caption = el.querySelector('figcaption')!;
  el.querySelectorAll('span, strong, small, b, button, dt, dd, label, legend').forEach((n) =>
    n.insertAdjacentHTML('beforebegin', ' '),
  );

  const state = el
    .querySelectorAll(':scope > output, :scope > .result, .instruction, .vault-total')
    .map(text);
  const details = el.querySelectorAll(':scope > dl, :scope > table, :scope > small').map(block);
  return blocks(['**' + text(caption) + '**', ...state, ...details]);
}

function block(el: HTMLElement): string {
  if (el.classList.contains('workspace')) return listing(el);
  if (el.classList.contains('bytecode')) return listing(el.querySelector('.workspace')!);
  if (el.classList.contains('instrument')) return diagram(el);
  if (el.classList.contains('comparison')) return dataTable(el.querySelector('table')!);
  if (el.classList.contains('pipeline'))
    return el.querySelectorAll('a').map(asMarkdown).join(' / ');
  switch (el.tagName) {
    case 'H2':
      return '## ' + el.text;
    case 'TABLE':
      return dataTable(el);
    case 'DL':
      return el
        .querySelectorAll('dt')
        .map(
          (dt) =>
            '- ' +
            converter.translate(dt.innerHTML) +
            ': ' +
            converter.translate(dt.nextElementSibling!.innerHTML),
        )
        .join('\n');
    case 'DETAILS':
      return blocks(el.querySelectorAll(':scope > *').map(block));
    default:
      return asMarkdown(el);
  }
}

function prose(page: SitePage, main: HTMLElement) {
  for (const a of main.querySelectorAll('a[href]'))
    a.setAttribute('href', target(a.getAttribute('href')!, page));
  if (page !== home) {
    return blocks([
      asMarkdown(main.querySelector('.chapter-action')!),
      ...main
        .querySelectorAll('.chapter-body > section')
        .flatMap((s) => s.querySelectorAll(':scope > *').map(block)),
    ]);
  }
  main
    .querySelectorAll('svg, .eyebrow span, .paths .mono, .tour-start, .proof-stack, h1')
    .forEach((n) => n.remove());
  main
    .querySelectorAll('a > code, .scope span, .paths strong, .execution-tests strong')
    .forEach((n) => n.insertAdjacentHTML('afterend', ' '));
  main.querySelectorAll('a > code').forEach((n) => n.insertAdjacentHTML('beforebegin', ' '));
  main.querySelectorAll('.proof-step a').forEach((n) => n.insertAdjacentHTML('afterend', ' '));
  main.querySelector('.scope a')!.insertAdjacentHTML('afterend', ' / ');
  return blocks(
    main
      .querySelectorAll(
        '.intro p, .actions a, .scope, .proof-step, .paths a, .sample h2, .sample p, .sample-links a, .sample .workspace',
      )
      .map(block),
  );
}

function preview(main: HTMLElement) {
  const container = main.hasAttribute('data-file') ? main : main.querySelector('[data-file]');
  const name = container?.getAttribute('data-file');
  const language = container?.getAttribute('data-language');
  const contents = container?.querySelector('.editor pre')?.text;
  if (!name || !language || !contents)
    throw new Error('Missing initial file for ' + main.getAttribute('class'));
  return blocks(['## ' + name, codeBlock(contents, language)]);
}

export function markdown(page: SitePage, html: string) {
  const main = parse(html, { blockTextElements: { script: true, style: true } }).querySelector(
    'main',
  )!;
  const index =
    page.path === '/source/'
      ? library()
      : page.path === '/playground/'
        ? playground()
        : page.path === '/artifacts/'
          ? artifacts()
          : undefined;
  const body = index ? blocks([index, preview(main)]) : prose(page, main);
  if (!body) throw new Error('Missing Markdown for ' + page.path);
  return blocks([
    '# ' + page.title,
    page.summary,
    link('Interactive page', page.path) + ' / ' + link('Agent index', '/llms.txt'),
    body,
  ]);
}
