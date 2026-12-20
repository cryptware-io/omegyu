import { useEffect, type ReactNode } from 'react';
import { SetupNotice } from './setup-notice';
import { Metadata } from './metadata';
import { markdownPath, pageAt } from './content/site';
import { Search } from './search';
import catalog from './generated/index.json';
import { Link, Links, Meta, Outlet, Scripts, ScrollRestoration, useLocation } from 'react-router';

import '@fontsource-variable/space-grotesk/index.css';
import '@fontsource-variable/inter/index.css';
import '@fontsource-variable/jetbrains-mono/index.css';
import { warm } from './checker';
import './styles.css';
import './tour.css';
import './guide.css';
import './library.css';
import './workbench.css';
import './setup.css';

export function Layout({ children }: { children: ReactNode }) {
  return (
    <html lang="en" suppressHydrationWarning>
      <head>
        <meta charSet="utf-8" />
        <meta name="viewport" content="width=device-width,initial-scale=1" />
        <link rel="icon" href="/favicon.svg" />
        <script
          dangerouslySetInnerHTML={{
            __html: `try{if(localStorage.getItem('omegyu-theme')==='light')document.documentElement.dataset.theme='light'}catch{}`,
          }}
        />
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
    </>
  );
}
