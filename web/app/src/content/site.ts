import { chapters, chapterPath } from './routes.ts';

export const origin = 'https://omegyu.cryptware.io';
export const absolute = (path: string) => new URL(path, origin).href;

export const home = {
  path: '/',
  title: 'Omegyu',
  group: 'Overview',
  summary:
    'Write EVM smart contracts in Lean 4. Prove their behavior and gas bounds in the same language, then compile them to EVM bytecode.',
  keywords: 'Lean 4, EVM smart contracts, verified compiler, formal verification, gas bounds',
};

export const guides = chapters.map((c) => ({ ...c, path: chapterPath(c.slug) }));
export const tools = [
  {
    path: '/playground/',
    title: 'Lean playground',
    summary: 'Check Lean proofs, deploy contracts to a local EVM, and call them in your browser.',
    keywords: 'Lean online editor, smart contract examples, EVM simulator',
  },
  {
    path: '/source/',
    title: 'Library',
    summary:
      'Browse the Lean source for Omegyu contracts, proofs, compiler passes, and the Prague EVM.',
    keywords: 'Lean standard library, source code, contract laws',
  },
  {
    path: '/artifacts/',
    title: 'Artifacts',
    summary:
      'Inspect the compiler stages, Solidity files, contract ABIs, bytecode, and execution traces.',
    keywords: 'compiler artifacts, optimized IR, assembly, ABI',
  },
].map((tool) => ({ ...tool, group: 'Tools' }));

export const sitePages = [home, ...guides, ...tools];
export type SitePage = (typeof sitePages)[number];
export const pageAt = (path: string) =>
  sitePages.find((page) => page.path === (path.endsWith('/') ? path : path + '/'));
export const markdownPath = (page: SitePage) => page.path + 'index.md';

export const artifactPath = (file: { group: string; name: string }) =>
  (file.group === 'Browser' ? '/runtime/' : '/sources/') + file.name;
