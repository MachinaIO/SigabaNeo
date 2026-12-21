# ExpLUT PE implementation and equivalence

**Partial verification.** The standalone programs run on the CPU and GPU.
Lean proves exact replay and fair-tape laws for the mathematical core.
The implication from device refinement to the same laws is proved, but
the concrete PTX does not yet discharge its premise. All small-profile
regressions pass. Calendar execution is verified through individual full-size
components and an initial segment of the end-to-end run.

## Standalone implementation

[explut_pe_core.cuh](explut_pe_core.cuh) provides the four methods of
`explut::pe::PE<L,M>`. It uses managed memory on CUDA, explicit synchronization
after each launch and the same job operators on the CPU. Setup samples the
trapdoor and the public matrices from words. Key generation evaluates the
public BP, samples the extension, solves each residual with the fixed-point
preimage sampler and checks each equation. Encryption builds the compact
ciphertext with no predicate input. Decryption evaluates the ciphertext with
the cached public matrices and contracts the anchor, helper, compressed and
output blocks. The identity extension contributes zero.

The reference for these choices is the local mxx checkout at
`1ddf8d93ce471bb9fec31de179604b6c613d8115`, in particular
`crates/pe/src/{setup,keygen,encryption,decryption}.rs` and
`crates/exponent-lut/src/rns_bgg/encoding/dynamic.rs`. This is a standalone
variant. Public matrices come from direct draws, the encryption secret is
ternary and there is no mxx hash expansion, artifact store or wire format.
The original Rust launcher remains separate. The dense PE engine supports
`small` and `smallNoisy` at N = 16, radix 2, W = 4, one or two BP steps and
two binary attributes. The calendar schedule is separate and described below.

### Reproduce

From the repository root, with CUDA 13.1, Python 3 and a C++17 compiler,

```sh
lake build
lake --dir AdvancedEncryption build > /tmp/explut-advanced.log 2>&1
python3 gpu/explut_pe/audit_equivalence.py /tmp/explut-advanced.log
python3 gpu/explut_pe/profiles.py
make -C gpu/explut_pe ARCH=sm_89 test cuda preimage-test preimage-cuda preimage-ptx
make -C gpu/explut_pe ARCH=sm_89 pe-test pe-cuda pe-ptx pe-ring-test
make -C gpu/explut_pe ARCH=sm_89 gpu-test preimage-gpu-test pe-ring-gpu-test
make -C gpu/explut_pe ARCH=sm_89 pe-compare
make -C gpu/explut_pe ARCH=sm_89 pe-stress
make -C gpu/explut_pe ARCH=sm_89 pe-calendar-test pe-calendar-cuda pe-calendar-ptx pe-calendar-compare
gpu/explut_pe/build/calendar-sm_89 --calendar-edge
gpu/explut_pe/build/calendar-sm_89 --calendar-sample
# Long end-to-end run
gpu/explut_pe/build/calendar-sm_89 --calendar-run
(cd gpu/explut_pe/lachesis_verify && bash verify.sh)
git diff --check
```

The root and AdvancedEncryption builds completed 19,890 and 10,721 jobs.
The log audit covered 88 exported theorems and eight definitions.
An independent traversal with `Lean.collectAxioms` checked 1,478 theorem
constants in 39 Practical modules. Both the generated-table comparisons and
the optional mxx checks for the two noisy records passed. In the previous
verification the separate Lean 4.35.0 Lachesis project built
20,714 jobs and passed 50 theorem checks and 18 decodes. Four host-schedule
theorems are shared between the projects. Every checked dependency list was
a subset of `propext`, `Classical.choice` and `Quot.sound`. The source scan for
proof placeholders and new axioms and `git diff --check` passed.

See [Lachesis verification](LACHESIS_VERIFICATION.md) for the first bootstrap,
regeneration and exact entry coverage. The standalone executable accepts
no argument for packed XOR, `--padded-one-step` for the fixed-address
one-query predicate and `--padded` for fixed-address XOR. The largest padded
test reserves 437,161,984 64-bit words for setup alone.

### Observed behavior

On the local RTX 4080 SUPER, all three host and device logs matched, including
word counts and 64-bit FNV-1a digests of the public and master keys, predicate
key with cache, ciphertext and phase. The test generator starts at 1584.
Digest equality is regression evidence. It does not establish equality on
all tapes. Each row below covers both messages and two unauthorized calls
per profile. The one-step predicate rejects a zero first symbol. XOR rejects
unequal symbols. An unauthorized output is an unrestricted bit.

| Tape and predicate | Authorized small | Authorized smallNoisy | CPU/GPU agreement |
| --- | --- | --- | --- |
| Packed XOR | 2/2 | 2/2 | Yes |
| Padded one-step | 2/2 | 2/2 | Yes |
| Padded XOR | 2/2 | 2/2 | Yes |

The original four-prime layout passed the preimage checks but failed
padded XOR on both authorized messages. Its largest absolute centered
error was about 4.77 × 10³⁵, above floor(q/4) ≈ 3.32 × 10³⁵.
`build/pe-check --legacy-four-prime` preserves that negative control
(exit 1). The current `small` shares the seven-prime q and p bases,
21 digits, 126 left columns, sampler width and key cutoff of `smallNoisy`.
Only the fresh error settings differ. Compact expansion still rounds.
An instrumented host replay measured absolute errors about 4.46 × 10³⁶
and 1.50 × 10³⁶ on `small` against floor(q/4) ≈ 4.11 × 10⁶².
The two matching CPU/GPU padded XOR phase digests are
`010118e8068342a1` and `06ac6d48b565fe60` for `small`, and
`d8e01452633c09a9` and `25500eecda1fdd77` for `smallNoisy`.
These tests establish no universal correctness bound.

[pe_ring_check.cu](pe_ring_check.cu) passed 32 dense N = 16 cases on each
of three prime bases on both devices. The full N = 32768 calendar product,
automorphism, downscaling and 30 Dc weights were checked on the host.
The existing preimage tests passed and the PTX audit found no f32, f64
or forbidden carry-chain instructions in 11 sampler and 28 PE entries
including their emitted device functions. SHA-256 of the PE translation
unit was `27df74f7e864aea990dd0f26ed899291c3e74d96ee52ed6b88f471497af1fd4b`,
identical in the Make and Lachesis builds.

### Calendar streaming verification

[The streaming engine](explut_pe_stream.cuh) instantiates N = 32768,
15 + 15 towers, 30 digits, 295 anchor columns, radix 16, 256 group
elements and 45 helpers. It visits the two-level radix tree depth first.
Each companion column is expanded five digit pairs at a time. The full
compact ciphertext alone would require 452,984,832,000 bytes at four
bytes per residue. Instead, the Enc producer supplies encrypted tiles
to EvalCT, which recomputes public branch matrices. Dec contracts the
extension rows from replayed key coordinates. The date BP uses states
0 through 7 with index state + 8 × symbol.

[Calendar ring](calendar_ring.cuh) uses packed 32-bit residues and 64-bit
Shoup arithmetic. [Calendar sampler](calendar_sampler.cuh) stages 256
frequency slots per tile, reuses packed lower triangles and works with
Q64.64 FFTs, LDL factors and integer CDT draws. Every sampled preimage
is checked against the original target in all q towers. The harness uses
deterministic indexed regression coins. The uniform public matrices are
sampled directly in NTT order. These choices and the FFT truncations
require separate refinement proofs.

Measured locally with CUDA 13.1, sm_89 and an RTX 4080 SUPER,

| Check | Observed result |
| --- | --- |
| CPU/GPU smoke | Identical logs, all 1,024 date pairs, sampler digest `fa76c55b5df9c2db`, PE digest `15f90e2bae39cdc7` |
| Full switching edge plus LUT, GPU | 55.13 s, digest `fa9ed4766e8dbcf1`, 7,219,445,764 bytes peak live PE tiles |
| Setup plus dense preimage, GPU | 82.32 s, all 32,768 slots factored, one equation verified, digest `71e0ed779d94375d`, peak process RSS 47,653,396 KiB |
| Calendar PTX | 29 entries, zero floating-point or forbidden carry-chain instructions, SHA-256 `9538ff92ced030ec182293baa35ae4132bb0e6b71684706af6f9ef9f598a413a` |

The tile count excludes separate spectral allocations, ring tables,
CUDA context and driver overhead. An independent GPU replay of the
22,911,254,528 extension coefficients rejected seed 1590 at the cutoff
and passed seed 1591, which the full fixture uses. A bounded 180-second
trial completed Setup (anchor `82cb2e829c3d2f05`, master
`74363b4a1b20f3d2`) and timed out during EvalPK. No allocation failure
occurred in the measured runs. A full run requires 512 public and 2,048
online branch visits plus sampling and contractions. End-to-end runtime,
peak memory, the remaining rows, authorized decryption and matching full
CPU/GPU logs have **not** been verified. The clear date BP accepts
February 29 and rejects February 30. As with the dense path, the
unauthorized decryption bit has no prescribed value.

## What Lean checks

Modules are under [Practical](../../AdvancedEncryption/PE/ExpLUT/Practical/).
The three closed maps in `FiniteInstances` are `FinitePE.smallPE`,
`FinitePE.noisyPE` and `FinitePE.calendarPE`.

* `FiniteProtocol` proves layout bounds and gives coefficient-level
  evaluation for BP tables with public-row omission, radix routing, Dc and
  phase contraction. `Fits` covers storage and elementary bounds. It does
  not entail success of fixed-point arithmetic or a decryption margin.
* `PracticalProfiles` and `PracticalTables` instantiate GPV widths, roots
  and integer tables. The zero reference perturbation is used only to
  populate a comparison field. No statistical assertion about that
  reference is made.
* `FiniteSampler` proves the exact triple, 128-trial, adaptive digit,
  perturbation and complete column laws, including abort. `column_exact`
  proves the equation on successful tapes. `column_tv` uses the existing
  ConcreteTV hypotheses. `FinitePE.keyGen_law`
  splits the extension tape from independent conditional column draws.
* `FiniteCore` defines injective fixed-length encodings of canonical
  coefficients, trapdoors, BP programs and attributes. The empty word
  propagates abort. The predicate is supplied to KeyGen and Dec, and the
  attribute and bit to Enc. Dec recomputes the public cache. Coins are
  MSB-first words. The padded layout reserves 128 words per uniform
  draw and 128 triples per CDT. The coupling lemmas cover fixed address
  permutations. Variable consumption in packed mode is a separate obligation.
* `PracticalMachine` compiles a bounded map into finite control. It reads
  coins, scans the input and emits one bit per transition. The clock is
  coin count + input bound + output bound + 2. This nonuniform construction
  can have an exponential state table. It provides no efficient uniform
  implementation or complexity certificate. `PracticalStages` proves
  halt and output for each tape and PMF equality for the joint transcript,
  including shared setup and independent later draws. The joint transcript
  includes secret outputs and is for verification only.
* `FiniteEvaluation` proves that the public projection is independent of the
  ciphertext and agrees with `Compact.evalPK` for the one-step query. It
  connects the actual KeyGen machine to the conditional column law through
  `tm_columns`.
* `FinitePE.tm_authorized` needs the transcript row identities, authorization
  and residual bound. The code does not prove those hypotheses for every
  generated ciphertext. `FinitePE.reduction` transfers a bound under
  `Alignment`. It leaves adaptive simulation and the endpoint estimates
  open. No PE security theorem is claimed.
* `Host.lean` links to the shared scheduling source. `PracticalDispatch`
  and `FinitePE.device_law` require pointwise device agreement, including
  abort, on every reachable input and tape under a permutation. The
  Lachesis launch graph has a separate per-action simulation hypothesis.
  Neither hypothesis has been proved for this executable.

## Remaining trust boundary

Lachesis checks scalar bodies, selected prefixes and inactive paths under
backed-memory contracts. The complete active loops, barriers, allocation
and transfer behavior, byte-to-coefficient conversion, cache equivalence,
CUDA failure handling and exact machine-word arithmetic through every call
are open. In particular the Lean specification uses mathematical arithmetic
and its abstract column law has no machine overflow branch. The source-to-PTX
compiler, PTX parser and external artifact comparisons, ptxas, CUDA runtime,
driver and hardware remain trusted for execution. No proof identifies the
distribution of the deterministic test generator with fair bits.
