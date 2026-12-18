#!/usr/bin/env bash
# With no format or ID filter, the runner visits every entry in the Prague index.
set -euo pipefail
cd lean
echo 'c58d21edf27a0e439f72452a109a1c14819f2912752dceb820a8d1fd89035504  testdata/ethereum/Prague/index.jsonl' |
  sha256sum -c -
timeout 3600s lake --wfail build fixtures
fixtures=.lake/build/bin/fixtures
timeout 1800s "$fixtures" index
timeout 600s "$fixtures" smoke
timeout 1200s "$fixtures" history
timeout 12600s "$fixtures" run -j "${FIXTURE_JOBS:-2}"
