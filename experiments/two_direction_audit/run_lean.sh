#!/bin/bash
# Usage: AXIOM=/path/to/built/lean-openssl run_lean.sh FILE.lean
# Checks one file against a built checkout of the pinned revision without modifying it. `lake` and `lean` 4.35.0 must be on PATH.
set -e
F=$(realpath "$1")
export LEAN_PATH=$(cd "${AXIOM:?set AXIOM to the built checkout}/spec" && lake env printenv LEAN_PATH)
cd "$(dirname "$F")" && exec timeout 600 lean "$F"
