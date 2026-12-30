#!/usr/bin/env bash
# Run the Core and Lean regressions followed by the selected Python tests.
#   ./tests/run.sh                      run everything
#   ./tests/run.sh --serial             run unittest discovery serially
#   ./tests/run.sh -j 2 --inner 1 test_project test_consumer
#   ./tests/run.sh --changed=HEAD       select tests affected by local edits
#   ./tests/run.sh --list               list test units without building
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ " $* " == *" --list "* ]]; then
  exec python3 -B python/tests/run_parallel.py "$@"
fi
python3 -B python/check_layout.py
python3 -B python/check_layout.py --project AssumptionLedger
python3 -B python/check_layout.py --project AdvancedCryptography
lake build > /dev/null
python3 -B SigabaNeoStd/Lattices/GPU/cuda/check_gpu.py --lean
lake -d AssumptionLedger build > /dev/null
(
  cd AdvancedCryptography
  lake build > /dev/null
  python3 -B PE/ExpLUT/GPU/cuda/check_explut_gpu.py --lean
  lake env lean ../tests/VerifiedCircuits.lean
  lake env lean ../tests/DirectNAND.lean
  lake env lean ../tests/OracleModels.lean
)
lake env lean tests/Standings.lean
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
