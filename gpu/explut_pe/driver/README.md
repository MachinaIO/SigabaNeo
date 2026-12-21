# ExpLUT PE runtime driver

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
