#!/usr/bin/env sh

# A wrapper script that runs Agda with wasmtime, for use in the test scripts.

set -eu
set -- "$AGDA_WASM" "$@"
if [ "${AGDA_DIR+x}" = x ]; then
    set -- --env "AGDA_DIR=$AGDA_DIR" "$@"
fi
exec wasmtime --env "PATH=$PATH" --env "PWD=$PWD" --env "HOME=$HOME" \
    --dir "/" --argv0 agda \
    "$@"
