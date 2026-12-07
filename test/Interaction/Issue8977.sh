#!/usr/bin/env bash
# Regression test for #8977. Changing .agda-lib flags during a check used
# to make Agda rebuild and reject the same imported interface indefinitely.
# The isolated import check read the edited flags while the caller still
# validated the resulting interface with its cached flags.
#
# Verify that the current invocation finishes with one check of the import
# and that a fresh invocation picks up the edited flags and rebuilds it.
set -euo pipefail

agda=$1
options=(--no-default-libraries --trace-imports=2 --color=never)

# Keep the project, generated interfaces, and Agda config in a temporary
# directory. Also clean up the child process if we stop the test early.
scratch=$(mktemp -d "${TMPDIR:-/tmp}/agda-issue-8977.XXXXXX")
agda_pid=
cleanup() {
  if [ -n "$agda_pid" ]; then
    kill "$agda_pid" 2>/dev/null || true
    wait "$agda_pid" 2>/dev/null || true
  fi
  rm -rf "$scratch"
}
trap cleanup EXIT

# bash executable is marked as trusted so it can be invoked from the Agda type checker
# and the EditLibrary fixture can replace the library file
# synchronously during type checking, before Agda starts on Target.
export AGDA_DIR="$scratch/config"
mkdir "$AGDA_DIR"
command -v bash > "$AGDA_DIR/executables"
cp Issue8977.agda Issue8977/EditLibrary.agda "$scratch/"
cd "$scratch"

# Target has no OPTIONS pragma. Its interface records the library flags
# that Agda used to check it. Prepare both versions of those flags.
printf 'module Target where\n' > Target.agda
printf 'name: issue8977\ninclude: .\nflags: %s\n' --cubical-compatible > Issue8977.agda-lib
printf 'name: issue8977\ninclude: .\nflags: %s\n' --without-K > next-library

# Watch the first invocation as it runs. Stop at the first failed
# validation on an unfixed Agda, or after a minute with no progress.
mkfifo output
"$agda" "${options[@]}" Issue8977.agda > output 2>&1 &
agda_pid=$!
exec 3< output
read_status=0
while IFS= read -r -t 60 line <&3 || { read_status=$?; break; }; do
  printf '%s\n' "$line"
  case "$line" in
    'Failed to validate just-loaded interface:'*)
      cat check.log >&2
      exit 1
      ;;
  esac
done > check.log
exec 3<&-
if [ "$read_status" -ne 1 ] || ! wait "$agda_pid"; then
  cat check.log >&2
  exit 1
fi
agda_pid=

# A successful run only counts if the edit happened and Target was checked
# exactly once.
if ! grep -qF 'flags: --without-K' Issue8977.agda-lib ||
   [ "$(grep -cE '^ *Checking Target \(' check.log)" != 1 ]; then
  cat check.log >&2
  exit 1
fi
echo 'Target checked once during the library edit.'

# A new invocation should see the edited flags and rebuild the old interface.
if ! "$agda" "${options[@]}" Target.agda > check.log 2>&1 ||
   ! grep -qE '^Checking Target \(' check.log; then
  cat check.log >&2
  exit 1
fi
echo 'Target rebuilt with the edited flags on the next run.'
