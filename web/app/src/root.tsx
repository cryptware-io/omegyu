import { useEffect, useLayoutEffect, useState, type ReactNode } from 'react';
import { SetupNotice } from './setup-notice';
import { Metadata } from './metadata';
import { home, markdownPath, pageAt, tools } from './content/site';
import { Search } from './search';
import catalog from './generated/index.json';
import {
  Link,
  Links,
  Meta,
  Outlet,
  PrefetchPageLinks,
  Scripts,
  ScrollRestoration,
  useLocation,
} from 'react-router';
import sheet from './site.css?inline';
import { warm } from './checker';
import { usePageQuery } from './catalog';

// The prerendered document owns the stylesheet across client navigations.
// Reuse it on hydration so the client bundle doesn't contain a second copy.
const styles =
  import.meta.env.DEV || import.meta.env.SSR
    ? sheet
    : document.getElementById('site-css')!.textContent;

export function Layout({ children }: { children: ReactNode }) {
  // A deep link selects a different file from the static preview. Reveal
  // the reader only when the router has applied the requested selection.
  const query = usePageQuery();
  useLayoutEffect(() => {
    if (query === location.search) delete document.documentElement.dataset.selecting;
  }, [query]);
  return (
    <html lang="en" suppressHydrationWarning>
      <head>
        <meta charSet="utf-8" />
        <meta name="viewport" content="width=device-width,initial-scale=1" />
        <link rel="icon" href="/favicon.svg" />
        <script
          dangerouslySetInnerHTML={{
            __html: `if(location.search)document.documentElement.dataset.selecting='';try{if(localStorage.getItem('omegyu-theme')==='light')document.documentElement.dataset.theme='light'}catch{}`,
          }}
        />
        <style id="site-css" dangerouslySetInnerHTML={{ __html: styles }} />
        <Metadata />
        <Meta />
        <Links />
      </head>
      <body>
        {children}
        <ScrollRestoration />
        <Scripts />
      </body>
    </html>
  );
}

// Prepare the navigation bar's destinations after the current page loads.
// The larger reference chapters load when a reader selects a chapter.
const destinations = [home.path, '/docs/', ...tools.map((tool) => tool.path)];

function NextPages() {
  const [ready, setReady] = useState(false);
  useEffect(() => {
    const connection = (
      navigator as Navigator & {
        connection?: { saveData?: boolean; effectiveType?: string };
      }
    ).connection;
    if (connection?.saveData || connection?.effectiveType?.includes('2g')) return;
    let timer: number;
    function schedule() {
      timer = window.setTimeout(() => setReady(true), 150);
    }
    if (document.readyState === 'complete') schedule();
    else window.addEventListener('load', schedule, { once: true });
    return () => {
      window.removeEventListener('load', schedule);
      clearTimeout(timer);
    };
  }, []);
  return ready && destinations.map((page) => <PrefetchPageLinks key={page} page={page} />);
}

function toggleTheme() {
  const data = document.documentElement.dataset;
  const light = data.theme !== 'light';
  data.theme = light ? 'light' : 'dark';
  try {
    localStorage.setItem('omegyu-theme', data.theme);
  } catch {
    // The selection still applies until the next full page load.
  }
}
function ThemeSwitch() {
  return (
    <button
      className="theme-switch"
      type="button"
      aria-label="Switch color theme"
      title="Switch between light and dark themes"
      onClick={toggleTheme}
    >
      <span className="to-light">
        <svg aria-hidden="true" viewBox="0 0 24 24">
          <circle cx="12" cy="12" r="4" />
          <path d="M12 2v2m0 16v2M2 12h2m16 0h2M5 5l1.6 1.6M17.4 17.4 19 19M5 19l1.6-1.6M17.4 6.6 19 5" />
        </svg>
      </span>
      <span className="to-dark">
        <svg aria-hidden="true" viewBox="0 0 24 24">
          <path d="M20.5 15.2A9 9 0 0 1 8.8 3.5a9.1 9.1 0 1 0 11.7 11.7Z" />
        </svg>
      </span>
    </button>
  );
}
function Brand() {
  return (
    <Link to="/" className="brand">
      <img src="/favicon.svg" width="32" height="32" alt="" />
      Omegyu
    </Link>
  );
}
export default function App() {
  const path = useLocation().pathname;
  const page = pageAt(path);
  useEffect(warm, []);
  return (
    <>
      <a className="skip" href="#main">
        Skip to content
      </a>
      <header className="site-header">
        <div className="wrap bar">
          <Brand />
          <nav aria-label="Main">
            <Link className={path.startsWith('/docs') ? 'active' : ''} to="/docs/">
              Docs
            </Link>
            <Link className={path.startsWith('/source') ? 'active' : ''} to="/source/">
              Library
            </Link>
            <Link className={path.startsWith('/artifacts') ? 'active' : ''} to="/artifacts/">
              Artifacts
            </Link>
            <Link className={path.startsWith('/playground') ? 'active' : ''} to="/playground/">
              Playground
            </Link>
          </nav>
          <div className="bar-tools">
            <Search />
            <ThemeSwitch />
            <a
              className="github-link"
              href="https://github.com/cryptware-io/omegyu"
              target="_blank"
              rel="noopener noreferrer"
              title="View Omegyu on GitHub"
            >
              <img
                src="/github.svg"
                width="20"
                height="20"
                alt="Omegyu on GitHub (opens in a new tab)"
              />
            </a>
          </div>
        </div>
      </header>
      <div id="main" tabIndex={-1}>
        <Outlet />
        <div className="setup-anchor">
          <SetupNotice />
        </div>
      </div>
      <footer className="wrap folio">
        <Brand />
        <span>Lean {catalog.toolchain} / Prague</span>
        <nav aria-label="Resources">
          <Link to="/docs/compiler/">Proof scope</Link>
          {page && (
            <a href={markdownPath(page)} type="text/markdown">
              Markdown
            </a>
          )}
          <a href="/llms.txt">Agent index</a>
        </nav>
      </footer>
      <NextPages />
    </>
  );
}
