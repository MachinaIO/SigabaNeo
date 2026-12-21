# ExpLUT PE runtime driver

## Standalone CUDA PE

Run from the parent directory. This mode builds the C++17/CUDA harness
and audits the corresponding PTX without accessing Rust or mxx.

```sh
ARCH=sm_89 ./run.sh pe-cuda small check
ARCH=sm_89 ./run.sh pe-cuda small run
ARCH=sm_89 ./run.sh pe-cuda calendar check
CALENDAR_SPILL=1 ARCH=sm_89 ./run.sh pe-cuda calendar run
```

The default `check` compares CPU and GPU output. It covers packed XOR and
padded one-step on both small profiles, or the bounded calendar smoke
fixture. The small `run` executes packed XOR on both profiles on the GPU.
The long calendar `run` enables timing for Setup, KeyGen and four streamed
ciphertexts in a single Dec batch. See the [memory requirements](../README.md)
before launching it. The deterministic coins and logged key digests are
for regression tests only.

## Fixed-point sampler

From the parent directory, the Rust launcher can build and invoke the standalone
C++17 or CUDA sampler directly. These modes require Rust edition 2024, Make,
Python 3 and the corresponding compiler. They do not access mxx.

```sh
./run.sh fixed small check
./run.sh fixed calendar check
./run.sh fixed small run
# Both fixed-cuda actions need a visible GPU.
ARCH=sm_89 ./run.sh fixed-cuda small run
ARCH=sm_89 ./run.sh fixed-cuda calendar check
```

The default action is `check`. The launcher propagates build and sampler
failures and requires a single matching layout record. It checks the number
of q and p primes, total q digits, anchor width, ring dimension, LUT radix
and lookup width. These commands exercise the sampler independently of PE.
The calendar draw uses a structured sparse fixture.
For test coverage and limits see [the sampler documentation](../README.md).

## Pinned mxx runtime

This Rust binary uses the actual mxx execution graphs and kernels. It depends
on an external mxx checkout, tested against revision
`1ddf8d93ce471bb9fec31de179604b6c613d8115`. Install Rust with edition 2024,
the mxx native dependencies including OpenFHE, and for CUDA the toolkit and
a compatible driver. Use a trusted checkout. The launcher creates a disposable
Cargo package under `build/` with path dependencies on the staged sources, starting resolution
from its Cargo.lock. Run one launcher at a time.

From the parent directory, with an absolute path to the checkout, run

```sh
export MXX_ROOT=/path/to/mxx
./run.sh cpu small run
./run.sh cpu date check
export CUDA_ARCH=80  # A100, adjust to the target SM
./run.sh cuda date check
./run.sh cuda small run
TMPDIR=/path/to/large/private/scratch ./run.sh cuda date run
```

The default action `check` constructs and checks parameters and the plaintext
predicate without initializing an execution backend. A CUDA check compiles
the GPU backend. The `run` action performs fresh Setup, KeyGen (including
EvalPK), Enc, and Dec (including EvalCT). Each stage uses the selected
runtime, registering both q and pq. The parent launcher applies `keygen.patch` before invoking this Cargo wrapper.
Use that launcher for all tests.

* `small` uses the two-bit equality program, n = 16, W = 4, radix 2,
  30-bit primes and 10-bit digits. It searches depths 4 through 16 with
  nonzero error, then exercises both message bits in a host artifact store.
  This configuration is insecure.
* `date` uses mxx's `average-w256-n32768-crt15x24-compact` configuration,
  radix 16 and 12-bit digits. It checks the window Jan 15 through Mar 15,
  accepting Feb 29 and excluding Feb 30, and encrypts one true bit for Feb 29.
  The file store streams stage artifacts under a private temporary directory.
  Allow substantial scratch capacity for uncompressed artifacts and intermediate
  values. The paper reports hundreds of GB even for logical data. Files can
  contain secrets. Normal exit cleans the directory, abrupt termination may
  leave it behind.

Both profiles request compact encodings, trapdoor standard deviation 4.578,
error standard deviation 3.19 and the mxx average noise model at exponent 128.
The driver checks the simulated decryption margin. It skips the external
lattice security estimator. Neither the simulation nor the round trips establish
security. The cleartext negative tests check predicate semantics only. The PE
interface returns an unconstrained rounded bit for unauthorized attributes.
