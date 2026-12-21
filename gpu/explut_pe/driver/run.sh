#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  pe-cuda)
    arch=${ARCH:-sm_80}
    if [[ ! $arch =~ ^sm_[0-9]+[a-z]?$ || $# -gt 3 ]]; then
      echo "Expected ARCH=sm_XX and pe-cuda small|calendar [check|run]" >&2
      exit 2
    fi
    cd ..
    case "${2:-}:${3-check}" in
      small:check) exec make ARCH="$arch" pe-ptx pe-compare ;;
      small:run) exec make ARCH="$arch" pe-ptx pe-gpu-test ;;
      calendar:check) exec make ARCH="$arch" pe-calendar-ptx pe-calendar-compare ;;
      calendar:run)
        make ARCH="$arch" pe-calendar-ptx pe-calendar-cuda
        export CALENDAR_TIMING=1
        exec "build/calendar-$arch" --calendar-run ;;
      *) echo "Usage: $0 pe-cuda small|calendar [check|run]" >&2; exit 2 ;;
    esac ;;
  fixed|fixed-cuda)
    mkdir -p build
    rustc --edition 2024 -D warnings fixed.rs -o build/fixed-driver
    exec build/fixed-driver "$@" ;;
esac
mxx=$(realpath "${MXX_ROOT:?Set MXX_ROOT to the mxx checkout}")
test -f "$mxx/crates/pe/Cargo.toml"
mkdir -p build
# Keep different CUDA source revisions distinct in Cargo's fingerprints.
dep=$(realpath --relative-to=build "$mxx")
[[ $dep =~ ^[a-zA-Z0-9_./-]+$ ]] || exit 2
cat > build/Cargo.toml <<TOML
[package]
name = "explut-driver"
version = "0.1.0"
edition = "2024"
[[bin]]
name = "explut-driver"
path = "../main.rs"
[features]
gpu = ["mxx-pe/gpu", "mxx-exponent-lut/gpu", "mxx-backends/gpu"]
[dependencies]
mxx-pe = {path = "$dep/crates/pe"}
mxx-backends = {path = "$dep/crates/backends"}
mxx-exponent-lut = {path = "$dep/crates/exponent-lut"}
tempfile = "3"
TOML
cp "$mxx/Cargo.lock" build/Cargo.lock
export LD_LIBRARY_PATH="/usr/local/lib:${LD_LIBRARY_PATH:-}"
case "${1:-}" in
  cpu) flags=();;
  cuda) flags=(--features gpu); export MXX_GPU_BACKEND=cuda;;
  *) echo "Usage: $0 cpu|cuda smallNoisy|date [check|run]" >&2; exit 2;;
esac
shift
exec cargo run --release --manifest-path build/Cargo.toml "${flags[@]}" -- "$@"
