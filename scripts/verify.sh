#!/usr/bin/env bash
# Check the library, the statements in Mathlib notation, and the axiom allowlist.
set -euo pipefail
cd "$(dirname "$0")/.."

lean --version
lake build
lake env lean Check.lean
lake env lean Audit.lean
