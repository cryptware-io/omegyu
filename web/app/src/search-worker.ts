import { loadModules } from './catalog';
import { indexModules, searchSource } from './search-source';

// Only the full-text search worker needs the entire Lean library.
void loadModules()
  .then(indexModules)
  .then((files) => {
    self.addEventListener('message', ({ data: query }: MessageEvent<string>) => {
      postMessage({ query, matches: searchSource(query, files) });
    });
    postMessage({ ready: true });
  })
  .catch(() => postMessage({ failed: true }));
