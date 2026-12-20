import { Link } from 'react-router';
import { filePath, sourcePath, folderPath, usePageQuery, type Modules } from './catalog';
import sources from './generated/modules.json';
import counter from './generated/counter.json';
import { exercises, playgroundPath } from './content/routes';
import { Workbench } from './workbench';
import catalog from './generated/declarations.json';
import { FileContent, FileReader } from './file-reader';
import { FileBrowser, type DocumentLink } from './explorer';
import { Arrow } from './arrow';
import { entries } from './artifact';

function index(files: Modules): DocumentLink[] {
  return Object.keys(files)
    .toSorted()
    .map((module) => {
      const folders = module.split('.');
      const name = folders.pop() + '.lean';
      return { folders, name, href: sourcePath(module) };
    });
}

function Breadcrumbs({ name }: { name: string }) {
  const parts = name.split('.');
  const base = parts.pop();
  const names: Record<string, string> = catalog.names;
  const builds = entries(name).map((k) => names[k]!);
  const moduleNames: Record<string, string> = catalog.modules;
  const example = moduleNames[name] ?? name;
  const target = exercises.find((ex) => ex.id === example)?.id;
  return (
    <>
      <div className="file-name">
        <nav className="crumbs" aria-label="Directory">
          {parts.length === 0
            ? 'Lean source'
            : parts.map((part, i) => (
                <Link key={i} to={folderPath(parts.slice(0, i + 1).join('.'))}>
                  {part}
                </Link>
              ))}
        </nav>
        <h1>{base}.lean</h1>
      </div>
      {(target || builds.length > 0) && (
        <nav className="file-relations" aria-label="Related files">
          {builds.map((n) => (
            <Link key={n} to={filePath(n + '.json')}>
              {n}.json <Arrow />
            </Link>
          ))}
          {target && (
            <Link to={playgroundPath(target)}>
              Edit in playground <Arrow />
            </Link>
          )}
        </nav>
      )}
    </>
  );
}

// A link to a law directory opens a direct child if there is one. Otherwise
// show the first nested file, with its ancestors expanded in the tree.
function entry(files: Modules, folder: string) {
  const prefix = folder + '.';
  const names = Object.keys(files)
    .filter((k) => k.startsWith(prefix))
    .toSorted();
  return names.find((k) => !k.slice(prefix.length).includes('.')) ?? names[0];
}

const links = index(sources);
const addresses: Modules = sources;

export default function Source() {
  const query = new URLSearchParams(usePageQuery());
  const folder = query.get('folder');
  const name = query.get('module') ?? (folder ? entry(sources, folder) : 'Counter');
  const url = name && Object.hasOwn(addresses, name) ? addresses[name] : undefined;
  const download = name?.split('.').at(-1) + '.lean';
  return (
    <main className="wrap source">
      <FileBrowser
        section="Library"
        files={links}
        active={name ? sourcePath(name) : ''}
        heading={name && url ? <Breadcrumbs name={name} /> : <h1>Module not found</h1>}
      >
        {name && url ? (
          <FileContent
            key={url}
            url={url}
            download={download}
            initial={name === 'Counter' ? counter.source : undefined}
          >
            {(text) => (
              <FileReader
                key={name}
                text={text}
                path={(from, to) => sourcePath(name, from, to)}
                actions={
                  <a download={download} href={url}>
                    Download <Arrow direction="down" />
                  </a>
                }
              >
                {(library) => (
                  <Workbench name={name} original={text} excerpt={text} library={library} />
                )}
              </FileReader>
            )}
          </FileContent>
        ) : (
          <p aria-live="polite">Choose another module in the file explorer.</p>
        )}
      </FileBrowser>
    </main>
  );
}
