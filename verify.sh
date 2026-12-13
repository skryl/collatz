#!/usr/bin/env bash
# From the pinned Lean toolchain. No downloads or generated proof files required.
set -euo pipefail
cd "$(dirname "$0")"
lake --wfail build
lake env leanchecker Collatz

# Public results use namespace Collatz and start in column one.
mapfile -t names < <(awk '/^theorem / { print "Collatz." $2 }' Collatz/*.lean)
(( ${#names[@]} ))
printf 'Independently rechecking %d theorems and their dependencies\n' "${#names[@]}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lake env leanexport Collatz -- "${names[@]}" > "$work/proofs"
lake check --paranoid --from-export "$work/proofs"
