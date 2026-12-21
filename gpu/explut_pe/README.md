# ExpLUT predicate encryption

This directory contains a Rust PE driver, a CUDA backend adaptation, and
independent host/device arithmetic checks. It is separate from Lake. The PE
implementation depends on mxx at commit
`1ddf8d93ce471bb9fec31de179604b6c613d8115`. The launcher exports that
revision from a local Git checkout into an ignored directory, patches the
private copy and builds against it. The original checkout is never edited.
See [driver prerequisites and storage](driver/README.md). Use one launcher
at a time. Linux, Git, GNU patch, coreutils and Bash are required.

```sh
cd gpu/explut_pe
export MXX_ROOT=/home/sora/codes/mxx
export CUDA_ARCH=80
make -j2 test cuda
./run.sh cpu date check
python3 profiles.py  # after building AdvancedEncryption
OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1 ./run.sh cpu small run
./run.sh cuda date check
# With an NVIDIA device and sufficient scratch space
make gpu-test
./run.sh cuda small run
TMPDIR=/path/to/private/scratch ./run.sh cuda date run
```

The date check runs the mxx parameter selector, noise simulation, layout
checks and clear predicate boundary cases. It does not execute PE.
The date run evaluates the two-symbol date program with W = 256, B = 16,
two rounds, 30 switching packages and 45 helpers. It uses the mxx checked
15-by-24-bit export, with a 15-prime auxiliary basis. This is a separate
configuration from the paper's measured Table 1. No benchmark or security
estimate is implied. The small run checks both encrypted payload bits on
an authorized input using fresh randomness and nonzero error.

## Execution and layout

* The driver calls mxx-pe setup, keygen, encrypt and decrypt in order on
  the same store. The stage graphs include EvalPK and EvalCT. The date
  store is file-backed. Both q and q || p are registered with the backend.
  The upstream PE graph and RNS BGG lowering handle the public first rows
  of input and switching packages, digit companions for the private rows,
  asymmetric Mul, key switching in Aut and radix-B LUT accumulation.
  See mxx crates/pe/src and crates/exponent-lut/src/rns_bgg.
* The GPU backend uses physical matrix views with one limb per prime.
  MatrixDecompose and MatrixCrt implement balanced digits and compact
  expansion. The driver keeps the upstream NTT, automorphism, and product
  kernels. `keygen.patch` fuses the `targets` parallel family directly into
  the `anchors` parallel loop in `crates/pe/src/keygen.rs`, avoiding a
  GPU wave-replay rebinding bug when a `FamilyGet` target feeds
  `sample_preimage` inside a `parallel` loop while remaining mathematically
  identical.
* `ring.cuh` and `slots.cuh` implement the independent integer reference
  kernels (including the NTT-domain slot permutation `sourceSlot(s, n, k)`
  proved in `AdvancedEncryption/PE/ExpLUT/Practical/SlotsNTT.lean`). Arrays
  are contiguous [polynomial][tower][coefficient]. One thread owns a
  butterfly pair, a permutation output, a product slot, or a disjoint
  coefficient slice. The harness synchronizes between NTT spans.
  Decompose emits [source tower][digit][target tower][coefficient].
  Dc processes one centered CRT weight and one coefficient per thread,
  dropping auxiliary primes by exact centered division. It requires
  kept < total <= MaxLimbs. Callers supply valid roots, inverses, odd
  indices, non-overlapping outputs and buffers of the stated dimensions.
  These reference kernels prioritize simple semantics over speed.
* make test uses C++17 and Python 3.8+ integer vectors derived from the
  Lean calendar basis. It compares every Dc digit with direct big-integer
  rounding, checks balanced reconstruction in all towers, compares NTT
  products with schoolbook convolution, and checks a two-round radix path
  against signed coefficient permutations. make gpu-test runs the same
  checks on device. Override ARCH=sm_XX for make, CUDA_ARCH=XX for Cargo.

## Lean boundary

Build with `lake build` at repository root, then `cd AdvancedEncryption && lake build`.
Import PE.ExpLUT.Practical. Params defines AlgOK, calendar, small (the
zero-error fixture), and smallNoisy (the driver run). AlgOK specifies
algebraic constraints. Proofs certifies all three records and Width
certifies the trapdoor-only cutoff for both noisy profiles. Run
`MXX_ROOT=/path/to/mxx python3 gpu/explut_pe/profiles.py` from the repository
root to compare the two noisy records with the driver.

CompactSecurity bundles the two fixed profiles with the Appendix B
programmer and one unauthorized predicate. This policy reads the first
symbol. The calendar profile uses the date dimensions with this test
policy. The actual date window and arbitrary adaptive policies are outside
that instantiation. Both preimage samplers specify ideal conditional laws.
SamplerError models rejection and gives transfer bounds conditional on a
numerical error budget. No floating-point error estimate is assumed proved.

Reduction proves the hybrid bound and the PE attribute-hiding requirement
conditional on the practical assumptions, endpoint estimates, a circular
simulation and costed transcript compilers for all admissible adversaries.
A frozen profile supplies no growing hardness claim or such compiler.
LayerFamily.registry is unchanged. No PTX proof is included.
