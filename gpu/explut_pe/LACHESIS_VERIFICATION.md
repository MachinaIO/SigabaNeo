# ExpLUT PTX verification

The standalone [Lachesis project](lachesis_verify/) checks **single-thread
instruction traces** and a **conditional scheduling theorem**. Twelve scalar
kernels have proofs from entry through exit. Both production `peDecode`
entries have a proof of the first active subtraction and of the complete
inactive path. The proofs leave the rest of those kernels and the other
production kernels open. No full device equivalence claim follows.

## Reproduce

Run from the repository root. An empty build cache requires Git, Bash, tar,
Elan with Lean 4.35.0 and Lake, a C toolchain, curl, and network access for
the pinned dependencies and Mathlib cache. Supply a local Git clone of
Lachesis containing commit `bf40794a187f21ede9e3550bc983d5f448fa6117`
via `LACHESIS_REPO`. The bootstrap script has a default path on this machine.

```sh
cd gpu/explut_pe/lachesis_verify
bash bootstrap.sh
bash verify.sh
```

The first command after changing directories extracts the pinned Lean
package into the ignored `upstream/` directory. It asks Lake to download a
subset of the Mathlib cache into `.lake/mathcache`, then compiles remaining
dependencies including FloatLib. A cold build involves over 20,000 Lake
jobs and can take substantial time and disk space. Subsequent checks with
the same dependencies need only `bash verify.sh`. Verification of the
recorded PTX files requires no CUDA device.

To regenerate from the CUDA sources, install Python 3 and CUDA 13.1
V13.1.80, then run in the same directory.

```sh
bash regenerate.sh
bash verify.sh
```

Regeneration invokes `nvcc -std=c++17 -O2 -arch=sm_89 -ptx` and removes
trailing blank lines. It regenerates the preimage tables, audits all 28
production entries in `generated/production.ptx`, then copies the module
header and both complete `peDecode` entries verbatim into `ptx/dispatch.ptx`
with [isolate_decode.py](lachesis_verify/isolate_decode.py). The production
file matches the Makefile's `build/pe-sm_89.ptx` byte for byte for this build.
The expected digests of the five proof inputs are recorded in
[artifacts.sha256](lachesis_verify/artifacts.sha256). All five assembled with
`ptxas -arch=sm_89` and passed the floating-point and carry-chain audit.
These are compilation and proof checks. They do not measure GPU execution.

## Statement and trust boundary

[Machine.lean](lachesis_verify/ExpLUT/Machine.lean) proves certificate
soundness against Lachesis `Valid`. A `Refines` theorem quantifies over
environments with that instruction list, entry PC zero, and backed memory
accesses. Each read specifies the supplied numeric word and its address and
requires the word to fit. Every access requires the model's `Env.elems` to
resolve it, including alignment. The trace lists exactly the input reads
and output stores in order. `Progress` supplies a finite sequence of valid,
fault-free steps ending at the exited PC. `Forced` proves uniqueness of
each step for all valid choices with the same input read record. An ALU
result left open by the model fails the certificate. `Progress.run` gives
a Lachesis `Run` and `Refines.launch` specializes to a `KLaunch.env`.

The trusted front end decodes the PTX with `Front.decodeKernelText`.
[ExpLUT/Decode.lean](lachesis_verify/ExpLUT/Decode.lean) elaborates scalar
bodies from that output. The kernel checks the proofs on those concrete
instruction lists. [Decode.lean](lachesis_verify/Decode.lean) reparses all
files, compares the scalar bodies structurally, and checks the large
entries' prefixes, special-register maps and exit targets. Always run
`verify.sh` after a PTX change, since Lake can reuse cached Lean modules.
These file-to-body checks execute outside the proof kernel. There is no
kernel proof of the parser or compiler. The memory contract leaves the
derivation of reads from launch bytes, global coherence, race freedom,
and whole-program `Prog.Safe` and realizability open.

## Coverage

All names below are in namespace `ExpLUT`. Counts include the extra exit
inserted by Lachesis. Scalar kernels require exactly one launched lane,
valid output storage, and canonical inputs under the stated bounds.
The scalar entry points in `pe_lachesis.cu` use the same functions from
`pe_shoup.cuh` as the CUDA paths in `pe_ring.cuh`. Their proofs apply to
the separately compiled scalar bodies. Inlining them into another PTX
body requires separate verification.

| PTX | Entry | Lines | Lean theorems and result |
| --- | --- | ---: | --- |
| core.ptx | shoup_mul | 16 | `shoup_trace`, `shoup_mul` store xw mod q |
| core.ptx | dif | 27 | `dif_trace`, `dif` store x+y and (x−y)w modulo q |
| core.ptx | dit | 27 | `dit_trace`, `dit` store x+yw and x−yw modulo q |
| core.ptx | aut | 25 | `aut_trace`, `slot_eq`, `aut` copy the sourceSlot word to slot s |
| core.ptx | dc_step | 32 | `dc_trace`, `dc_step` store nearest(d,z) mod q for signed z |
| probes.ptx | limb_add | 15 | `add_trace`, `limb_add` store the low 128 bits of the magnitude sum |
| probes.ptx | limb_sub | 15 | `sub_trace`, `limb_sub` store the difference modulo 2^128 |
| probes.ptx | limb_mul | 26 | `mul_trace`, `limb_mul` store product bits 64 through 191 |
| probes.ptx | root_step | 11 | `root_trace`, `root_step` accept the candidate t exactly when t² ≤ x |
| probes.ptx | scaled_root | 165 | Decoded only |
| probes.ptx | lookup | 46 | `lookup_rank` reaches PC 18 with floor(total × u / 2^64) in registers 15 and 12 |
| pe.ptx | pe_factor | 18 | `pe_factor_trace`, `factor_eq`, `pe_factor` store floor(w × 2^64 / q) |
| pe.ptx | pe_mac | 21 | `pe_mac_trace`, `pe_mac` store (acc + xw) mod q |
| pe.ptx | pe_phase | 13 | `pe_phase_trace`, `pe_phase` store (y − z) mod q |
| dispatch.ptx | peDecode (small) | 1291 | `decode_active` reaches PC 23, `decode_inactive` exits via PC 1289 |
| dispatch.ptx | peDecode (smallNoisy) | 2654 | `decode_active` reaches PC 23, `decode_inactive` exits via PC 2652 |
| preimage.ptx | setupKernel | 3849 | `setup_inactive` exits via PC 3847 when CTA or thread x is nonzero |
| preimage.ptx | preimageKernel | 11324 | `sample_inactive` exits via PC 11322 when index ≥ count and index fits unsigned 64 bits |

[Decode.lean](lachesis_verify/Decode.lean) lists the exact mangled names.
The preimage entries use a 64-bit count and size. The streamed kernels in
the same PTX file have no trace proofs here. The production decoder runs
one CTA of 32 threads with a logical count of one. The active prefix reads
the first modulus, ciphertext message and second public message row.
Register 24 contains their message difference modulo that first prime for
coefficient zero. The row corrections, final bit decision and stores are
outside this prefix.

The statements use the same formulas as the Practical sources in the
other toolchain. They do not import those modules.

- Shoup assumes 2q < 2^64, canonical operands, and the host-supplied
  floor(w × 2^64 / q). The separate `pe_factor` proof needs q < 2^31,
  w < q, v < 2^64, r < q, and vq + r = 2^64. It leaves construction of v
  and r to the host. The butterfly contracts take precomputed twiddles.
  The twist, stage schedule, inverse scaling and whole NTT remain outside.
- `SlotsNTT.lean` supplies the reverse-loop specification. For n = 2^e,
  e ≤ 31 and k < 2n the gather computes its source index. Use odd k and
  disjoint buffers for the permutation. The address arithmetic is 64-bit,
  so the host must avoid pointer wraparound.
- `Decompress.lean` defines nearest division. The proof covers one odd
  dropped modulus d with canonical residues and a supplied inverse of d
  modulo q. It omits the complete tower schedule.
- The probes call `Pair.add`, `Pair.sub`, `middle`, `isqrtScaled`, and
  `CDT.lookup` from the original headers. The limb contracts match
  `FixedPoint.lean` on Q64.64 magnitudes. Outputs are high word first.
  The sign, overflow and bad flags remain open. The integer search step
  is an independent scalar probe for t < 2^32. It does not certify the
  full 96-step scaled-root loop. The lookup prefix assumes 1–192 bins.
  Binary search, active LDL factorization, CDT construction, rejection
  sampling, and the active SamplePre path have no end-to-end proof here.

## Host schedule

[Host.lean](lachesis_verify/ExpLUT/Host.lean) models encoded input and
coin buffers, transfer, launch, wait, readback, and output. `dispatch_eq`
proves the valid schedule returns the supplied device transform.
`readback_before_wait` rejects premature readback. `execute_eq` and
`execute_law` compose the four stages and preserve the entire transcript
under the stated per-call agreement and joint tape coupling.

[Launch.lean](lachesis_verify/ExpLUT/Launch.lean) enumerates the successful
small-profile launch order, including each EvalPK and EvalCT edge, helper,
and LUT job and their logical thread counts. Use shapes (4, 24, steps)
and (7, 126, steps) for the two layouts, with one or two steps.
`graph_serial` proves that explicit waits serialize the jobs.
`graph_refines` and `graph_law` transfer a per-action memory simulation to
the four-stage computation. The backend supplies CPU effects and kernel
semantics. The model leaves concrete buffer sizes and addresses, failure
paths, thread safety, and the simulation for the actual CUDA backend open.
The Lean 4.36 Practical project also builds the shared Host source. It does
not import Lachesis binaries from Lean 4.35.

## Axiom audit

Each of the 50 exported theorems has an explicit `#print axioms` check.
`verify.sh` checks the inventory and reruns every query on the built
library. The report is written to `generated/axioms.log`. The allowed
set for each theorem is `propext`, `Classical.choice`, and `Quot.sound`.
The other checked lemmas beyond the coverage and schedule sections are
`prefixCert`, `refineCert`, `Progress.run`, `Refines.launch`, `high`,
`select`, `minus`, `reduce`, `shoup_eq`, `sum_eq`, `diff_eq`, and
`carry_eq`.
