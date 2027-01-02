#!/usr/bin/env bash
# Run the Core and Lean regressions followed by the selected Python tests.
#   ./tests/run.sh                      run everything
#   ./tests/run.sh --serial             run unittest discovery serially
#   ./tests/run.sh -j 2 --inner 1 test_project test_consumer
#   ./tests/run.sh --changed=HEAD       select tests affected by local edits
#   ./tests/run.sh --list               list test units without building
set -euo pipefail
cd "$(dirname "$0")/.."
for arg in "$@"; do
  [[ "$arg" == -- ]] && break
  if [[ "$arg" == --list ]]; then
    exec python3 -B python/tests/run_parallel.py "$@"
  fi
done
python3 -B python/check_layout.py
python3 -B python/check_layout.py --project AssumptionLedger
# A removed proof module can leave an importable .olean behind. Require
# the source before building, then audit the freshly built declaration.
proof_module=PE.ExpLUT.GPU
proof_source="AdvancedCryptography/${proof_module//.//}.lean"
if [[ ! -f "$proof_source" ]]; then
  echo "GPU audit failed for AdvancedCryptography.ExpLUT. Missing proof source $proof_source" >&2
  exit 1
fi
# Suppress routine output without discarding the failing module and diagnostic.
lake --quiet --log-level=error build
lake env lean -s 131072 tests/GPURuntimeProofs.lean
lake env lean -s 131072 tests/MP12Proofs.lean
timeout 180s lake env lean -s 131072 --run tests/GPUCircuitCosts.lean
python3 -B SigabaNeoStd/Lattices/GPU/Trapdoor/cuda/check_mp12_gpu.py --lean
lake -d AssumptionLedger --quiet --log-level=error build
(
  cd AdvancedCryptography
  lake --quiet --log-level=error build AdvancedCryptography "$proof_module"
  lake env lean ../tests/VerifiedCircuits.lean
  lake env lean ../tests/DirectNAND.lean
  lake env lean ../tests/OracleModels.lean
  lake env lean -s 131072 --run ../tests/GPURuntime.lean
)
LEAN_PATH="$PWD/AdvancedCryptography/.lake/build/lib/lean" \
  python3 -B SigabaNeoStd/Lattices/GPU/cuda/check_gpu.py --lean \
    --submission PE.ExpLUT AdvancedCryptography.ExpLUT "$proof_module" \
    AdvancedCryptography.ExpLUT.GPU.backend AdvancedCryptography.ExpLUT.GPU.images \
    AdvancedCryptography.ExpLUT.GPU.correct
lake env lean tests/Standings.lean
lake env lean tests/Asymptotic.lean
lake env lean tests/Submission.lean
lake env lean tests/Circuit.lean
lake env lean tests/Quiet.lean
lake env lean tests/FirstBit.lean
lake env lean tests/DirectPrograms.lean
lake env lean tests/DirectDrivers.lean
lake env lean tests/Paper.lean
lake env lean tests/FixedCircuits.lean
lake env lean tests/FixedRejections.lean
if [[ "${1:-}" == "--serial" ]]; then
  shift
  if [[ "$#" -ne 0 ]]; then
    echo "--serial runs all tests and takes no arguments" >&2
    exit 2
  fi
  SIGABA_TEST_JOBS=1 exec python3 -B -m unittest discover -s python/tests -v
fi
exec python3 -B python/tests/run_parallel.py "$@"
