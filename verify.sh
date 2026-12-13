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
# The pinned Lake tries to cover /run/user after binding / read-only.
# On minimal Linux hosts without /run/user, also mask its parent inside
# the child namespace. Keep all the usual sandbox restrictions intact.
if [[ ! -d /run/user && -z ${COMPARATOR_BWRAP:-} ]]; then
    cat > "$work/empty-run" <<'BWRAP'
#!/usr/bin/env bash
set -eu
if [[ "$1" == --ro-bind && "$2" == / && "$3" == / ]]; then
    shift 3
    exec bwrap --ro-bind / / --tmpfs /run "$@"
fi
exec bwrap "$@"
BWRAP
    chmod +x "$work/empty-run"
    export COMPARATOR_BWRAP="$work/empty-run"
fi
lake check --paranoid --from-export "$work/proofs"
