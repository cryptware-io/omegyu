set shell := ["bash", "-euo", "pipefail", "-c"]

default:
    just --list

# Typecheck a package or module, including its imports.
build target="Omegyu":
    cd lean && lake --wfail build {{quote(target)}}

# Check one file relative to lean/ after building its imports.
check file:
    cd lean && lake env lean -DwarningAsError=true {{quote(file)}}

# Run the Lean regression driver.
test:
    cd lean && lake --wfail test

# Select Prague fixture IDs by format and substring, or run the full corpus.
[positional-arguments]
prague *filters:
    cd lean && lake --wfail build fixtures
    cd lean && .lake/build/bin/fixtures run -j "${FIXTURE_JOBS:-2}" "$@"

# Write example ABIs, layouts and bytecode.
artifacts dir="artifacts":
    cd lean && lake --wfail exe artifacts {{quote(dir)}}

# Check the downstream package and export four deployment artifacts.
export:
    cd foundry && lake --wfail build Counter
    cd foundry && lake env lean -DwarningAsError=true --run Main.lean

# Run local constructor, proxy and upgrade tests.
foundry: export
    cd foundry && forge fmt --check && forge test --offline --use solc

# Compare compiled artifacts with Solidity and replay the transactions in Lean.
compare dir="artifacts":
    cd lean && timeout 300s node ../web/app/scripts/compare.ts {{quote(dir)}}

# Install the pinned site packages.
docs-install:
    cd web/app && timeout 1200s npm ci

# Start the docs and playground.
docs:
    cd web/app && timeout 21600s npm run dev

# Produce a static site with checked examples.
site:
    cd web/app && timeout 3600s npm run build

# Serve the static build with shared memory enabled.
preview:
    cd web/app && timeout 21600s npm run serve
