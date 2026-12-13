#!/usr/bin/env bash
# Run from a clean checkout or from a workspace with an existing Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --paranoid ) ]]; then
  echo "Usage: $0 [--paranoid]" >&2
  exit 2
fi
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lake --wfail build
lake env leanchecker --verbose ComponentDensity

mapfile -t theorems < <(awk '/^theorem / {print "Collatz." $2}' ComponentDensity.lean ComponentDensity/*.lean)
(( ${#theorems[@]} > 0 ))
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
{
  echo 'import ComponentDensity'
  printf '#print axioms %s\n' "${theorems[@]}"
} > "$tmp/Axioms.lean"
lake env lean "$tmp/Axioms.lean" | tee "$tmp/axioms"
# Require one result per declaration and allow only the standard Lean axioms.
for name in "${theorems[@]}"; do
  line=$(grep -F "'$name' " "$tmp/axioms")
  if [[ $line == "'$name' does not depend on any axioms" ]]; then continue; fi
  prefix="'$name' depends on axioms: ["
  [[ $line == "$prefix"*']' ]] || { echo "Unexpected result for $name" >&2; exit 1; }
  list=${line#"$prefix"}
  list=${list%]}
  IFS=',' read -ra axioms <<<"$list"
  for axiom in "${axioms[@]}"; do
    case ${axiom# } in
      propext|Quot.sound|Classical.choice) ;;
      *) echo "Unexpected axiom for $name: $axiom" >&2; exit 1;;
    esac
  done
done
echo "Checked axioms of ${#theorems[@]} public theorems"
if [[ ${1:-} == --paranoid ]]; then
  lake env leanexport ComponentDensity -- "${theorems[@]}" > "$tmp/export"
  lake check --paranoid --from-export "$tmp/export"
fi
