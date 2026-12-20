# How the site checks and runs contracts

## Publish the guide

The [content build](../app/scripts/content.ts) starts the native build,
the browser library and Lasm together. They share a [worker limit](../app/scripts/content/work.ts)
based on the available CPU cores and memory. [Lake builds the imports](../app/scripts/content/native.ts)
once. Native Lean then checks each standalone snippet in a fresh process
and treats warnings as errors.

[The counter trace](../app/snippets/Trace.lean.in) publishes the original
assembly and the result of `optimiseChecked`. It checks that the certified
runtime decodes to the latter before publishing either listing. The
[pipeline](../app/src/content/pipeline.ts) sets their order in Artifacts,
the compiler guide and the home page chip.

The trace records creation, two
increments, an unknown selector and a read. [The Merkle driver](../app/snippets/Paths.lean.in)
checks openings before and after a change. The diagrams show these
specific computations. The [comparison driver](../app/scripts/content/benchmark.ts)
measures matching [Solidity and Lean scenarios](../../lean/Examples/Solidity/README.md).
The [deployment chapter](../app/src/content/deployment.tsx) reads commands
from the [Lake guide](../../docs/getting-started.md) and
[Foundry starter](../../foundry/README.md). The Solidity compiler checks
the same Forge scripts that readers can open in Artifacts.

The build publishes Lean modules from `Omegyu` and `Examples`, selected
test sources, exercises and [compiler products](../app/scripts/content/files.ts).
Keep private material out of those inputs. Full-text search loads a
separate corpus. The [native Lean executable](../app/scripts/Hovers.lean)
elaborates each file and reads types and declaration locations from
Lean's information trees.
[The publisher](../app/scripts/content/hovers.ts) shares that data between
a module and its listings. The editor discards published hints after an edit.

On reload, the [editor](../app/src/hints.ts) first checks which token the
pointer covers. If the browser clears that information, the editor can
restore a visible hint from the tab's session storage. It checks the
published file and character position at the saved coordinates. It saves
no source text and skips edited drafts.

### Load a page

The [page layout](../app/src/root.tsx) includes the [shared stylesheet](../app/src/site.css)
in the HTML. The browser can paint the page without fetching a stylesheet.
Client navigation reuses the same styles. The [publisher](../app/scripts/postbuild.ts)
uses Vite's manifest to preload the editor and its static imports on pages
with a workbench. The browser fetches Vim separately when a reader enables it.

Guide pages reserve space for line numbers in read-only code previews so
long lines wrap as they do in CodeMirror. The HTML also includes each
published build's contract name and byte counts. Readers can follow links
below the examples while the editor and full artifacts load.

The Library, Artifacts and Playground pages include the initial file in
the HTML. CodeMirror takes over when it loads. For a link to a specific
file, the page hides the default preview until the router reads the URL.
The file trees fetch other files on selection. The Library uses
content hashes in its file URLs. Artifacts uses the published filenames.

The [introductory chapters](../app/src/content/start.tsx) share the
playground examples. Readers can open either chapter without downloading
the rest of the guide. Hovering over or focusing a chapter link prepares
that chapter's code.

The site starts prefetching the main navigation destinations 150 ms after
the page loads. It skips this step when the browser reports Data Saver
or a 2G connection. The [navigation tests](../app/tests/e2e/discovery.chromium.spec.ts)
check the requests in each mode. [Lean startup](#check-a-draft) runs
independently on every visit.

### Show code in the guide

Use [Code](../app/src/code.tsx) for code blocks. The guide, playground,
library and artifacts share the [snippet view](../app/src/snippet.tsx)
and [CodeMirror setup](../app/src/code-view.ts). The same tokenizer
colors a standalone example before and after CodeMirror loads.

- Set `readOnly` and specify the language for standalone files. The
  editor stays locked even when the reader enables Vim. The
  [Solidity excerpts](../app/src/content/parallel.tsx) link to the full
  files in Artifacts. Build panels mount ABI and bytecode editors when
  readers expand them.
- Set `readOnly={false}` with a language to let readers edit and rewind
  an example without invoking Lean. Set `vim={false}` to omit Vim.
- Pass `full` for a Lean listing that belongs to the browser project.
  The editor checks the excerpt in its original file. Set `check`,
  `build` or `vim` to `false` to disable each tool independently.
  A standalone file can share a name with a playground example without
  inheriting its build or hover data.

### Rebuild after a change

Run `npm run content` in `web/app` in the docs shell. The build reports
how many files it compiled or reused. The [import graph](../app/scripts/content/imports.ts)
tracks the source and transitive project imports of each file. Keep each
project import on a separate line. The host and browser compilers use
separate caches because they target different word sizes.

The [cache](../app/scripts/content/cache.ts) checks the input key and
the SHA-256 digest of each output. An incomplete build leaves no valid
stamp for the failed task. Cache a report only if its driver and imports
determine every output. The transaction comparison always runs against
fresh Solidity builds. Lean also reports the browser import list on
every build. See [the CI guide](../../ci/README.md) for the files that
persist between jobs.

The [fixture index](../../lean/testdata/ethereum/README.md) determines the
displayed Prague inventory. The site checks its SHA-256 digest. Only the
[execution workflow](../../.github/workflows/prague.yml) runs the full
corpus. The [transaction theorem](../../lean/Omegyu/Evm/Prague/Execution.lean)
states a separate result about the model.

## Check a draft

[Lasm](https://github.com/Millillion/lasm) precompiles the small models and
[preview runner](../app/snippets/Run.lean.in). The content build writes a
`lean-toolchain` file next to the generated runner so Lasm uses the
[browser version](../app/scripts/content/browser.ts) independently of the
repository's native toolchain. The editor runs
[Lean 4.35 for WebAssembly](https://github.com/cauli/lean4/tree/953605ff64eec6e52c4ea231908c77e12fd685eb)
in a worker. [The library entry point](../app/snippets/Library.lean) selects
the playground imports. [The packager](../app/scripts/content/browser.ts)
adds the dependencies of every published file, including helpers outside
the library index. Lean stores objects in `.olean` files using the target
word size. The browser needs 32-bit modules. On x86-64 Linux,
[Nix supplies a native 32-bit compiler](../lean.nix) from the same
revision as the WebAssembly compiler. Other hosts use the
[WebAssembly driver](../app/scripts/wasm.cjs) to build those modules.
The packager splits the runtime into content-addressed files.

Tabs can share verified library files. Each tab has its own compiler and
drafts. If Chromium can't read a slice of a shared file after a reload,
the [worker](../app/scripts/worker.js) reads the original file and takes
the same byte range. The [setup test](../app/tests/e2e/lean/setup.spec.ts)
checks this path with the Airdrop example.

**Check** elaborates the current file and checks its proofs. Imported files
keep their published contents. The browser doesn't send drafts to a checking
service. It has a bounded stack and a time limit per request. Use the
[native toolchain](../../lean-toolchain) for release checks, large contracts
and expensive certificates. [OmegyuNative](../../lean/native/README.md)
loads a host library for curve operations and stays outside the browser imports.

**Build** checks the draft, then runs [the artifact encoder](../app/snippets/Build.lean).
Native Lean uses the same encoder for [published builds](../app/scripts/content/contracts.ts).
Each listing has a separate export so edits to one contract can reuse
unrelated builds. The [example arguments](../app/snippets/Samples.lean.in)
use the ABI types of the Quorum and Verifier contracts.
Creation code excludes constructor arguments. The runtime template reserves
zero bytes for the immutable suffix. A deployment with immutables can
therefore have a different hash.

## Run browser tests

[Playwright](../app/playwright.config.ts) shares one static server and
a CPU and memory budget across all browsers. Chromium, Firefox and WebKit
each run up to three UI workers. Their [fixture](../app/tests/e2e/ui.ts)
blocks compiler archives in all tabs. Published hovers, Lasm and the local
EVM still run in the browser. [Startup notice tests](../app/tests/e2e/notice.chromium.spec.ts)
control downloads themselves and run with other Chromium UI tests.

The `chromium-lean` project runs alongside the UI tests. Each compiler
worker needs room for the library, a WebAssembly heap and extra tabs.
On a four-core runner with 16 GiB of memory, one compiler worker runs
alongside up to three UI workers. CI reports failures in the job log.
Local runs keep traces on failure. Compiler traces include screenshots
and actions and omit the download bodies.

The [playground tests](../app/tests/e2e/lean/builds.spec.ts) reuse a
compiler within each worker. Between examples they leave the playground
to discard the EVM and editor, then clear saved drafts. Each build
checks the source again and compares the new artifact with the published
one. The [startup tests](../app/tests/e2e/lean/setup.spec.ts) use fresh
browser contexts to exercise downloads, cache repair and tab sharing.

## Execute a build

The [playground worker](../app/src/evm/worker.ts) starts a
[Prague VM](../app/src/evm/chain.ts) using
[revm-wasm](https://github.com/wighawag/revm-wasm). The
[session](../app/src/evm/engine.ts) binds the ABI to a successful creation.
Reads discard state changes. Reverts can consume gas. Leaving the playground
or clearing the chain ends the session. This independent VM helps explore
examples. The compiler theorems use [Omegyu's EVM](../../lean/Omegyu/Evm/README.md).

## Retain the browser toolchain

[The Nix package](../lean.nix) pins the two
[upstream archives](https://github.com/cauli/lean4/actions/runs/41118199770).
The [documentation job](../../ci/README.md#check-the-documentation)
caches the archives separately from the compiled modules. If the mirror
is unavailable locally, use an authenticated GitHub CLI and run
`python3 ci/browser-lean.py` from the repository root before entering
the docs shell. Nix checks both downloads against the hashes in the flake.

The upstream retention date is January 28, 2027. GitHub can evict an
Actions cache. Preserve both original archives in a binary cache before
then. To keep local copies, run these commands from the repository root.

```sh
mkdir -p .direnv
nix build .#browserLean.archives.native .#browserLean.archives.wasm \
  --out-link .direnv/lean-browser-input
```

Keep both output links. On a new host, restore the fixed-output paths
from the cache or use a mirror with the same digests. When upgrading,
update both hashes, check the worker entry points, and run a valid and
an invalid proof.

## Publish Markdown and link previews

The [page catalog](../app/src/content/site.ts) supplies the routes, search
terms, canonical URLs, and page descriptions. [The HTML head](../app/src/metadata.tsx)
includes structured data, Open Graph and X card metadata, and links to the
[agent index and Markdown pages](../README.md#read-the-site-as-markdown).
Search also matches chapter slugs and keywords. For example, both
`linked contracts` and `gas across contracts` open the vault guide.

After prerendering, [the exporter](../app/scripts/content/markdown.ts)
reads the static HTML. It preserves the code that the editor displays
before JavaScript starts, converts comparison tables, and reports the
initial state of interactive figures. The vault table includes every
method in the generated study. The explorer and playground indexes include
the initial file and link to the complete files from the build. They
exclude local edits.

[The publication step](../app/scripts/postbuild.ts) writes the sitemap
and `robots.txt`. The sitemap lists the canonical HTML pages. HTTP
headers keep duplicate Markdown copies out of search results while
allowing direct access.

To update the shared preview image, run `npm run prerender`, then
`npm run card` in `web/app` in the docs shell. [The capture script](../app/scripts/card.ts)
renders the homepage chip and typefaces in Chromium at 1200 by 630 pixels.
Review [the PNG](../app/public/omegyu.png) at thumbnail size. Commit it
with the design change and rerun `npm run prerender` to copy it into the
build. Run `npm run e2e -- --project chromium discovery.chromium.spec.ts`
to check the published metadata, Markdown, and links.

## Serve the static build

React Router prerenders [the routes](../app/src/content/site.ts) and
a 404 page. Serve only `web/app/build/client` over HTTPS or localhost.
Use directory indexes, `application/wasm` for Wasm, and both isolation
headers from [the headers file](../app/public/_headers). The editor needs
shared WebAssembly memory. Cache content-addressed files across releases
and revalidate HTML and named artifacts. The [preview server](../app/scripts/serve.ts)
uses the same isolation headers. Use Wrangler to check the deployment headers.

## Check the guide's examples

The following changes each typechecked in isolation and failed when the
original law was restored.

| Theorem | Change rejected |
| --- | --- |
| `Walkthrough.routes` | Add a public reset handler |
| `Counter.count_reads` | Replace the installed getter with `pure 0` |
| `Withdraw.conservation` | Return the original balance for a successful debit |
| `Access.unchanged` | Write the new value for a foreign caller |
| `Bitmap.recover` | Divide by 255 when computing the word index |
| `Message.cap` | Settle the maximum of the two amounts |

See [the handler laws](../../lean/Examples/Access/ManagedLimit/Laws.lean)
and [the compiler guarantees](../../docs/architecture.md) for the scope
of the proofs.
