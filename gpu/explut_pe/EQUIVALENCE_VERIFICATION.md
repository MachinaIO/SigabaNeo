# ExpLUT PE implementation and equivalence

**Partial verification.** The standalone programs run on the CPU and GPU.
Lean proves exact replay and fair-tape laws for the mathematical core.
The implication from device refinement to the same laws is proved, but
the concrete PTX does not yet discharge its premise. There is a reproducible
authorized decryption failure in the small four-prime fixture.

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
two binary attributes. The calendar layout has Lean definitions and
arithmetic tests only. A complete calendar PE implementation would need
streaming and tiled memory management.

### Reproduce

From the repository root, with CUDA 13.1, Python 3 and a C++17 compiler,

```sh
lake build
lake --dir AdvancedEncryption build > /tmp/explut-advanced.log 2>&1
python3 gpu/explut_pe/audit_equivalence.py /tmp/explut-advanced.log
make -C gpu/explut_pe ARCH=sm_89 test cuda preimage-test preimage-cuda preimage-ptx
make -C gpu/explut_pe ARCH=sm_89 pe-test pe-cuda pe-ptx pe-ring-test
make -C gpu/explut_pe ARCH=sm_89 gpu-test preimage-gpu-test pe-ring-gpu-test
make -C gpu/explut_pe ARCH=sm_89 pe-compare
# Reproduces the two small-profile failures. Exits nonzero.
make -C gpu/explut_pe ARCH=sm_89 pe-stress
(cd gpu/explut_pe/lachesis_verify && bash verify.sh)
git diff --check
```

The root and AdvancedEncryption builds completed 19,890 and 10,721 jobs.
The new AdvancedEncryption modules printed axiom dependencies for 84 exported
theorems and six definitions. The separate Lean 4.35.0 Lachesis project built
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
| Padded XOR | **0/2** | 2/2 | Yes |

In the last row, the decrypted bits for `00, m=0` and `11, m=1` are 1 and
0 respectively. The centered constant-coefficient errors reconstructed by
[compare_pe.py](compare_pe.py) are −477289637143240627151677565538880599 and
427824727557105315493884792546256997. Both exceed the quarter-modulus
bound in magnitude (floor = 332305247264261391301971285029960824).
The four preimage equations passed. The zero fresh-error setting on
`small` still involves rounding during compact expansion. No universal
correctness claim for these parameters follows from the tests.

[pe_ring_check.cu](pe_ring_check.cu) passed 32 dense N = 16 cases on each
of three prime bases on both devices. The full N = 32768 calendar product,
automorphism, downscaling and 30 Dc weights were checked on the host.
The existing preimage tests passed and the PTX audit found no f32, f64
or forbidden carry-chain instructions in 11 sampler and 28 PE entries
including their emitted device functions. SHA-256 of the PE translation
unit was `27df74f7e864aea990dd0f26ed899291c3e74d96ee52ed6b88f471497af1fd4b`,
identical in the Make and Lachesis builds.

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
