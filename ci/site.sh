#!/usr/bin/env bash
set -euo pipefail
cd web/app
timeout 1200s npm ci
timeout 3600s npm run build
timeout 300s npm run typecheck
timeout 180s npm run format
timeout 180s npm run lint
timeout 600s npm test
timeout 4800s npm run e2e
