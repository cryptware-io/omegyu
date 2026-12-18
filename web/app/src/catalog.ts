import { useSyncExternalStore } from 'react';
import { useLocation } from 'react-router';
import catalog from './generated/index.json';

export type Modules = Record<string, string>;
let request: Promise<Modules> | undefined;

export function loadModules() {
  request ??= fetch(catalog.index)
    .then(async (response) => {
      if (!response.ok) throw new Error('Could not load the module index.');
      return (await response.json()) as Modules;
    })
    .catch((error) => {
      request = undefined;
      throw error;
    });
  return request;
}

export function folderPath(folder: string) {
  return '/source/' + (folder ? '?folder=' + encodeURIComponent(folder) : '');
}
function lineHash(line?: number, to?: number) {
  return line ? '#L' + line + (to && to !== line ? '-L' + to : '') : '';
}
export function sourcePath(name: string, line?: number, to?: number) {
  return '/source/?module=' + encodeURIComponent(name) + lineHash(line, to);
}
export function filePath(name: string, line?: number, to?: number) {
  return name.endsWith('.lean')
    ? sourcePath(name.slice(0, -5), line, to)
    : '/artifacts/?file=' + encodeURIComponent(name) + lineHash(line, to);
}
// The static HTML is built without query parameters. React Router supplies
// the actual location on hydration and each subsequent navigation.
const subscribe = () => () => {};
export function usePageQuery() {
  const { search } = useLocation();
  return useSyncExternalStore(
    subscribe,
    () => search,
    () => '',
  );
}
