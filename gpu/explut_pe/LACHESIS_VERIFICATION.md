# ExpLUT PTX verification

The standalone project in `lachesis_verify/` checks **single-thread instruction traces**.
Nine scalar entry points have proofs from entry through exit. The CDT probe has
a prefix proof, and the two driver kernels have proofs for inactive threads.
The complete setup and sampling algorithms remain open.

## Reproduce

Run from `gpu/explut_pe/lachesis_verify` on this machine.

```sh
bash bootstrap.sh
bash verify.sh
```

The bootstrap script extracts the Lean package from the local Lachesis clone at
`bf40794a187f21ede9e3550bc983d5f448fa6117` into the ignored `upstream/`
directory. Set `LACHESIS_REPO` to override the local clone path. The standalone
toolchain is Lean 4.35.0. The manifest pins dependencies. A cold bootstrap
needs those dependencies and can take substantial time. With the local
checkout and caches populated, `lake build` builds the proofs offline.
The parent Lean package is untouched.

To recompile the PTX, run `bash regenerate.sh` before verification. It needs
CUDA 13.1 V13.1.80 for the recorded outputs, Python 3, and the preimage
sources. This child checkout lacked those sources and the Practical Lean
files. I used the adjacent grayling checkout read-only. In this layout run

```sh
EXPLUT_SRC=../../../../grayling/gpu/explut_pe bash regenerate.sh
bash verify.sh
```

Regeneration uses `nvcc -std=c++17 -O2 -arch=sm_89 -ptx` and removes blank
lines following the final brace. The expected SHA-256 digests in
[artifacts.sha256](lachesis_verify/artifacts.sha256) are checked independently.
The preimage tables are regenerated locally. Each PTX file also assembled
with `ptxas -arch=sm_89`. All three files had zero floating-point or
carry-chain matches in the audit. No GPU execution was measured.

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
The CUDA entry points are separate from the production dispatch.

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
| probes.ptx | lookup | 48 | `lookup_rank` reaches PC 19 with floor(total × u / 2^64) in registers 16 and 13 |
| preimage.ptx | setupKernel | 3806 | `setup_inactive` exits via PC 3804 when CTA or thread x is nonzero |
| preimage.ptx | preimageKernel | 10080 | `sample_inactive` exits via PC 10078 when index ≥ count and index fits signed 32 bits |

The exact C++ entry names in `preimage.ptx` are

```text
_Z11setupKernelPKN6explut3pre7SamplerILi4ELi3ELi2ELi2ELi2ELi8EE5InputEPNS2_7OfflineEPi
_Z14preimageKernelPKN6explut3pre7SamplerILi4ELi3ELi2ELi2ELi2ELi8EE5InputEPKNS2_7OfflineEPKmSA_iiPNS2_4DrawEPi
```

The statements use the same formulas as the Practical sources in the
other toolchain. They do not import those modules.

- Shoup assumes 2q < 2^64, canonical operands, and the host-supplied
  floor(w × 2^64 / q). The butterfly contracts take precomputed twiddles.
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

## Axiom audit

Every exported theorem has an explicit `#print axioms` check.
`verify.sh` checks the inventory and reruns every query on the built
library. The report is written to `generated/axioms.log`. The allowed
set for each theorem is `propext`, `Classical.choice`, and `Quot.sound`.
The additional checked lemmas beyond the coverage table are
`prefixCert`, `refineCert`, `Progress.run`, `Refines.launch`, `high`,
`select`, `minus`, `reduce`, `shoup_eq`, `sum_eq`, `diff_eq`, and
`carry_eq`.
