#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
    fixed|fixed-cuda|pe-cuda) exec driver/run.sh "$@" ;;
esac
revision=1ddf8d93ce471bb9fec31de179604b6c613d8115
repo=$(realpath "${MXX_ROOT:?Set MXX_ROOT to the mxx checkout}")
# Cache the exact source tree for both backends. Never patch a user's checkout.
mkdir -p build
digest=$(sha256sum keygen.patch | cut -d' ' -f1)
tree="$PWD/build/$revision-$digest"
if [[ ! -d $tree ]]; then
    stage=$(mktemp -d "$PWD/build/stage.XXXXXXXX")
    git -C "$repo" archive "$revision" Cargo.toml Cargo.lock crates | tar -x -C "$stage"
    patch -d "$stage" -p1 --fuzz=0 < keygen.patch
    mv -T "$stage" "$tree"
fi
export MXX_ROOT="$tree"
exec driver/run.sh "$@"
