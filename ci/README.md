# Verify and release Omegyu

[Verify Omegyu](../.github/workflows/verify.yml) runs on pull requests and
pushes to `master`. [Prague execution tests](../.github/workflows/prague.yml)
runs on pushes to `master` and on demand. Both workflows can run from the
Actions tab. Pin every third-party action to a reviewed commit.

Each push to `master` cancels earlier queued or running checks for that
branch. Updating a pull request cancels its previous verification run.
Verification and Prague use separate concurrency groups. Manual runs and
release checks use their run IDs so a push can't cancel them.

The [shared Nix setup](../.github/actions/nix/action.yml) checks out the
[pinned submodules](submodules.py) before Nix reads the flake. Each attempt
has a two-minute limit. A failed checkout retries after 5 seconds, then
after 15 seconds. A third failure stops the job.

| Check | What fails the job |
| --- | --- |
| [Repository](repository.sh) | A workflow, shell, Nix, Python, documentation or secret check fails |
| [Lean](typecheck.sh) | A library, example, test, executable, script or snippet fails to check, or the regression driver fails |
| [New project](consumer.sh) | The Lake walkthrough fails to build, export creation code or describe the constructor ABI |
| [Prague](prague.sh) | The index changes, a shared allocation is missing, or the smoke, history or full execution run fails |
| [Distribution](check-release.sh) | Sources disagree, Lake needs to rebuild a cached module, or the consumer fails to export its artifacts |
| [Native consumer](../nix/native-template/Main.lean) | The standalone executable returns the wrong point or the [Lean evaluator](NativeEval.lean) fails a curve check |
| [Deployment](deploy.sh) | Local Cast or Forge transactions fail, or the post-upgrade state differs from the expected state |
| [Website](site.sh) | The build, type checks, formatting, lint, unit tests or browser journeys fail |

The deployment job uses a disposable Anvil instance. The Prague job reads
the checked-in fixtures with the Lean runner and the pinned curve library.
The site job never deploys the website.

## Check the documentation

Run `nix develop .#docs -c ci/site.sh` from the repository root. The
workflow runs `ci/site.sh build` and `ci/site.sh test` on one runner.
Each check reads the same static build. The script waits for all checks
and fails if any command fails.

Before the build, [the archive importer](browser-lean.py) restores the
WebAssembly and 32-bit Lean archives. On a cache miss it downloads the
original GitHub Actions artifacts, with the flake's mirror as a fallback.
Nix checks the [pinned hashes](../web/lean.nix) before the runner saves
the archives. An outage at the mirror no longer affects a warm cache.

After the build, the workflow saves Lake outputs, browser modules,
editor data and native reports. A separate cache holds npm downloads
for the current lockfile. The caches exclude the published site, browser
profiles and test results. A change to the pinned toolchain starts a new
cache. A source change can restore a compatible
cache and [rebuild affected modules](../web/docs/ARCHITECTURE.md#rebuild-after-a-change).
The site checks and browser tests run even on an exact cache hit.

## Publish a release

1. Bump `version` in [lakefile.toml](../lakefile.toml) using
   `major.minor.patch`. Update the dependency examples, the
   [native template](../nix/native-template/flake.nix) and migration guidance.
   Merge the reviewed change into `master`.
2. In GitHub Actions, select **Publish a Lake release**. Choose
   **Run workflow** on `master`. The workflow derives the tag from the
   package version and runs both verification workflows on that commit.
3. Check the release page and the SHA-256 sums. Try the
   [downstream walkthrough](../docs/getting-started.md) with the new tag.

The [release job](../.github/workflows/release.yml) publishes only if
`master` still points to the tested commit and the tag is unused. Only
the publishing job can write repository contents. It downloads archives
from that workflow run and executes no code from them. A tag collision
requires a new version. If the branch advances, rerun from the current tip.

Each release includes a source archive, a Foundry starter with local sources,
a Lake cache for each supported platform and `SHA256SUMS`. Preserve the
names that `lake pack` assigns to the caches. The default GitHub source
archive contains the whole repository.

## Reproduce a check

Use the shells and commands from the failing workflow. The Linux
distribution check is `nix build .#checks.x86_64-linux.distribution`.
For the local deployment check run `just foundry` and `ci/deploy.sh` in
`nix develop`. Select individual fixture IDs with `just prague` followed
by a format and a substring. A full corpus run can take much longer.

The depth-one checkout gives Gitleaks the entire snapshot. On a full
local clone, the same command checks the latest diff. The only path
excluded by the script is the Prague tree with its [public test keys](../lean/testdata/ethereum/README.md).
CI checks the Git tree ID first. For a fixture update, verify the upstream
archive digest, compare each JSON file byte for byte and scan the tree
with `gitleaks dir --redact lean/testdata`. Confirm every finding belongs
to the public vectors before updating the tree ID and index digest.

[The scanner configuration](../.gitleaks.toml) keeps the default rules.
Three exact Lean expressions bind an ERC-20 handle or compute a storage
key. They would otherwise match the generic API key rule. Do not exclude
entire source files or suppress findings with inline comments.
