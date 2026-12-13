#!/usr/bin/env bash
# Replay the library, then independently check each public theorem and its dependencies.
set -euo pipefail
cd "$(dirname "$0")"
lake --wfail build
lake env leanchecker --verbose Collatz

# All public theorems use a single namespace and begin at column one.
mapfile -t theorems < <(awk '/^theorem / { print "Collatz." $2 }' Collatz/*.lean)
(( ${#theorems[@]} > 0 ))
echo "Exporting ${#theorems[@]} public theorems with their dependencies"
proofs=$(mktemp)
trap 'rm -f "$proofs"' EXIT
lake env leanexport Collatz -- "${theorems[@]}" > "$proofs"
lake check --paranoid --from-export "$proofs"
