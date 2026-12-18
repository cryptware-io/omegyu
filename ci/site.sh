#!/usr/bin/env bash
# Keep the build and tests on one runner. CI can save the compiler caches
# between these steps. With no arguments, run both in the same shell.
set -euo pipefail
cd web/app
case ${1:-all} in
  build|all)
    timeout 1200s npm ci --prefer-offline
    timeout 4500s npm run build
    if [[ ${1:-all} == build ]]; then exit 0; fi
    ;;
  test) ;;
  *)
    echo 'Usage: ci/site.sh [build|test|all]' >&2
    exit 2
    ;;
esac
# All checks read the same static build. Preserve each command's exit status.
timeout 300s npm run typecheck & types=$!
timeout 180s npm run format & format=$!
timeout 180s npm run lint & lint=$!
timeout 600s npm test & unit=$!
timeout 4800s npm run e2e & browsers=$!
status=0
for check in "$types" "$format" "$lint" "$unit" "$browsers"; do
  wait "$check" || status=1
done
exit "$status"
