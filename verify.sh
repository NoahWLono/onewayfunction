#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -Enw 'sorry|admit|axiom|unsafe|native_decide|sorryAx' OWF.lean OWF/*.lean; then
  echo "Found a forbidden source token" >&2
  exit 1
fi
lake build
lake env lean Audit.lean
