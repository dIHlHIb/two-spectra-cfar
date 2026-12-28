#!/bin/sh
# dIHlHIb. AI-generated. No human review.
set -eu
cd "$(dirname "$0")"
lean --version | grep 'version 4\.19\.0[ ,)]'
work=.proof-$$
mkdir "$work"
cleanup() {
    for name in Core Signs; do
        if test -f "$work/$name.olean"; then unlink "$work/$name.olean"; fi
    done
    rmdir "$work"
}
trap cleanup EXIT
export LEAN_PATH="$PWD/$work"
lean -j1 -o "$work/Core.olean" Core.lean
lean -j1 -o "$work/Signs.olean" Signs.lean
lean -j1 Shape.lean
lean -j1 Moves.lean
