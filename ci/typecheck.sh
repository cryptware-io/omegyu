#!/usr/bin/env bash
# Include modules outside the umbrella imports and scripts outside Lake libraries.
set -euo pipefail
timeout 4500s lake --wfail build Omegyu
timeout 1200s lake -d foundry --wfail build Counter
timeout 900s ci/consumer.sh
cd lean
timeout 7200s lake --wfail build Examples Tests tests fixtures artifacts checkCost nativeGas
for source in scripts/*.lean ../web/app/scripts/*.lean ../web/app/snippets/*.lean; do
  echo "Checking $source"
  timeout 1200s lake env lean -DwarningAsError=true "$source"
done
timeout 3600s lake --wfail test
