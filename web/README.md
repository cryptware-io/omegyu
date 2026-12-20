# Documentation site and playground

Start the site from the repository root. Install packages on the first
run and after a lockfile change.

```sh
git submodule update --init lean/native/gnark-crypto
nix develop .#docs
just docs-install
just docs
```

Open the URL that Vite prints. The first build checks the examples and
prepares the browser compiler. Lasm downloads its Lean libraries. On
NixOS, enable nix-ld for the prebuilt Lasm tools. For a static preview,
run `just site`, then `just preview` and open
[localhost on port 4321](http://127.0.0.1:4321/).

## Change a page

- Register a chapter in [navigation](app/src/content/routes.ts) and
  [the guide](app/src/content/guide.ts). Use headings that describe tasks.
- Use [Listing](app/src/content/topic.tsx) for a checked Lean excerpt.
  In the [first two chapters](app/src/content/start.tsx), use
  [Example](app/src/content/section.tsx) to select a playground file
  without loading the rest of the guide.
  Use [Code](app/src/code.tsx) with `readOnly`, `language`, `name` and
  `text` for a standalone file, or `Terminal` for a shell command.
  See [the Foundry guide](app/src/content/deployment.tsx) for examples.
- Edit [exercise files](app/snippets) or [contracts](../lean/Examples)
  and select excerpts by declaration. Run `npm run content` from
  `web/app` after a Lean change. The [incremental build](docs/ARCHITECTURE.md#rebuild-after-a-change)
  reports how many files it reused.
- Run `npm run typecheck`, `npm run lint` and `npm run format` in
  `web/app`. Select a Vitest test with `npm test -- -t 'pattern'`.

## Read the site as Markdown

Open **Agent index** in the footer to find a guide by task. Select
**Markdown** to read the current page without loading the editor.

| Path | Contents |
| --- | --- |
| `/llms.txt` | A short index of all pages, grouped by topic |
| `/llms-full.txt` | All pages in one Markdown document |
| `/docs/linked-contracts/index.md` | One guide, including the vault gas table |
| `/source/index.md` | Lean modules grouped by namespace, with links to the complete files |
| `/artifacts/index.md` | Solidity, compiler outputs, execution traces, and builds |
| `/playground/index.md` | Examples with source, guide, and playground links |

To fetch another page, append `index.md` to its path ending in `/`.
The static build generates these files. After a site-only change, run
`npm run prerender` in `web/app` with the latest content build, then
`npm run serve`. Follow [the publishing guide](docs/ARCHITECTURE.md#publish-markdown-and-link-previews)
to update the link preview.

## Test a browser change

Run Playwright from `web/app` against the latest static build. Set
`PLAYWRIGHT_PORT` if the preview already uses port 4321. The Linux docs
shell supplies Mesa so headless WebKit can run without a desktop driver.

| To check | Run |
| --- | --- |
| A page in all three browsers | `npm run e2e -- -g 'dark is the default'` |
| Navigation in Firefox | `npm run e2e -- --project firefox -g 'dark is the default'` |
| A real Lean build in Chromium | `npm run e2e -- --project chromium-lean -g 'DoubleHash certificate'` |

Use the [UI fixture](app/tests/e2e/ui.ts) for tests that work with
published data. Put tests that load the compiler in
[the Lean test directory](app/tests/e2e/lean). Use the
[`.chromium.spec.ts` suffix](app/tests/e2e/notice.chromium.spec.ts)
for Chromium features that don't need a full compiler. See
[how the tests share resources](docs/ARCHITECTURE.md#run-browser-tests).

## Use the editors

Standalone examples such as the Foundry starter use the same CodeMirror
view as the playground. You can select and copy these examples. Only
listings with **Edit** or **Rewind** support changes.

Press **Ctrl+K** or **Cmd+K** to search. In **Library** and **Artifacts**,
filter the file tree by path. On a phone, select **Browse files**. Click a
line number, then Shift-click a second number to share a range. Click the
code or press **Escape** to clear it.

Hover over a name for its type. Ctrl-click, Cmd-click or press **F12** to
open the definition. Choose **Edit** to change a listing. **Check** checks
the entire file. Move the cursor into a proof to inspect its goals. Choose
**Build** to compile a contract. **Rewind** restores the published source.
The playground saves drafts locally. Inline edits last until you leave
the page or change files.

Select **Vim** once to start editors in normal mode. Press **i** to edit,
**Escape** to return to normal mode and **gd** to go to a definition.
Pause on a name for its type. Moving the pointer selects the mouse hover.

Lean starts loading on page entry, including on metered connections.
The initial download is several hundred megabytes. The progress notice
distinguishes cached files from transfers. Published hovers load separately.
See [the site architecture](docs/ARCHITECTURE.md) for hosting requirements,
browser limits and the sources of published results.

## Publish the site

The [Wrangler configuration](app/wrangler.jsonc) serves the static build.
From `web/app` in the docs shell, use `npm run preview` for a local
preview. For an authorized deployment, check the Cloudflare account and
worker name, then run `npm run deploy -- --name WORKER_NAME` with the
existing site's name. The public configuration uses `omegyu-docs` as its
default. Keep account credentials outside the repository.
