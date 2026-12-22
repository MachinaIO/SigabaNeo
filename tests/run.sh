#!/usr/bin/env bash
# All tests (docs/DESIGN.md). Run from anywhere; the core must be buildable.
#   ./tests/run.sh    build the core, then the Python tests (python/tests): the trusted check on
#                     the cases and on bad proofs; the client on a DAG checkout; the DAG's
#                     verifier (statuses, semantic IDs, the syntactic filter); its tools (precheck,
#                     decisions, records, statuses, index, init); Formalpedia's conversion
# The Python tests run in parallel (python/tests/run_parallel.py); its arguments pass through:
#   ./tests/run.sh --changed       only the tests the changes since origin/main can affect
#   ./tests/run.sh check client    only the units whose name contains a pattern
#   ./tests/run.sh -j 4 --inner 1  fewer processes at once (each Lean process takes a few GB)
#   ./tests/run.sh --serial        everything in one process, in order (unittest discover)
set -u
cd "$(dirname "$0")/.."
lake build >/dev/null || { echo "core build failed"; exit 2; }
lake env lean tests/Standings.lean || exit 2
lake env lean tests/Submission.lean || exit 2
lake env lean tests/OracleModels.lean || exit 2
if [ "${1:-}" = "--serial" ]; then
  SIGABA_TEST_JOBS=1 python3 -m unittest discover -s python/tests -v
else
  python3 python/tests/run_parallel.py "$@"
fi
