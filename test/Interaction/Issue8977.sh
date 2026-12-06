#!/usr/bin/env bash
set -euo pipefail

agda=$1
options=(--no-default-libraries --trace-imports=2 --color=never)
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

export AGDA_DIR="$scratch/config"
mkdir "$AGDA_DIR"
command -v bash > "$AGDA_DIR/executables"
cp Issue8977.agda Issue8977/EditLibrary.agda "$scratch/"
cd "$scratch"

printf 'module Target where\n' > Target.agda
printf 'name: issue8977\ninclude: .\nflags: %s\n' --cubical-compatible > Issue8977.agda-lib
printf 'name: issue8977\ninclude: .\nflags: %s\n' --without-K > next-library

# Stop at the first failed validation, since an unfixed Agda retries forever.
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
