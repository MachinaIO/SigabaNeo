# ExpLUT for GrowingBranchingPE

The archived experiment defaults to **Stage 27, timeline**. Its encryption work is
`Θ_S(κ⁷ (log₂ κ)⁸)`. The [ledger verdict](evidence/timeline-verdict.json)
records 716 replayed modules, a matching problem, and an eligible premise.

All variants keep the problem in [GrowingBranchingPE.lean](../../AdvancedCryptography/PE/GrowingBranchingPE.lean).
The program reads one byte per layer and has arbitrary fixed positive width
`S`. The correctness and attribute-hiding targets are both `2^κ`.
The checked theorem is `AdvancedCryptography.ExpLUT` in the materialized
`PE.ExpLUT` module. The recorded source revision is listed below.

The [problem snapshot](evidence/problem.json) comes from the unmodified
`AdvancedCryptography` project. No caller-approved reference was supplied.
The verifier checks agreement with this local snapshot. Its six Lean
sources match the [original snapshot](evidence/archive/problem.json) after
the namespace change from `AdvancedEncryption` to `AdvancedCryptography`.
The construction uses the problem's permitted CircularRingLWE family with
a different parameter regime. Correctness has no hardness premise.
Attribute hiding is conditional on the declared premise with growth
`2^(32κ)`. Ledger eligibility concerns
the registered premise and the required growth comparison.

## Archived results

Each pair `(d,e)` denotes the circuit's work order
`Θ_S(κ^d (log₂ κ)^e)`. The exponent of the logarithm is the second component.
These are symbolic rates for the implementation circuit, with no inference
about wall-clock speed or crossover sizes.

The rows link to the saved reports. Original and Stage 27 use the
`AdvancedCryptography` namespace. The other reports use the earlier
`AdvancedEncryption` namespace. Current [NAND scoring](#current-nand-scoring)
uses the requested algorithms in priority order.

| Source | Enc | Dec | KeyGen | Setup | Evidence |
| --- | --- | --- | --- | --- | --- |
| [Original](evidence/original-score.json) | (29,0) | (29,0) | (32,0) | (32,0) | Baseline report |
| [19 recursive](evidence/archive/recursive-score.json) | (8,6) | (11,7) | (11,7) | (9,6) | [Verified](evidence/archive/recursive-verdict.json) |
| [22 compact](evidence/archive/compact-score.json) | (8,5) | (11,4) | (11,4) | (9,3) | [Rejected](evidence/archive/compact-verdict.json) |
| [24 striped](evidence/archive/striped-score.json) | (8,5) | (11,7) | (11,7) | (9,6) | [Verified](evidence/archive/striped-verdict.json) |
| [25 fft](evidence/archive/fft-score.json) | (7,10) | (11,7) | (11,7) | (9,6) | Lake build and circuit report |
| [26 adaptive](evidence/archive/adaptive-score.json) | (7,9) | (11,7) | (11,7) | (9,6) | [Verified](evidence/archive/adaptive-verdict.json) |
| [27 timeline](evidence/timeline-score.json) | (7,8) | (11,7) | (11,7) | (9,6) | [Verified](evidence/timeline-verdict.json) |

The original JSON files retain their historical metadata. Their recorded
scores belong to the archived experiment. Compare new submissions using
the exact NAND counts below.

The Stage 22 ledger could not decide eligibility of the symbolic regime
constant for the attribute-hiding premise. That experiment is excluded
from the verified ranking. Some later projects reuse its source files while
replacing its dimensions and associated proofs.

## What changed

Define `b = ⌈log₂(256 S)⌉`, `l = ⌈log₂(κ+1)⌉`,
`l' = ⌈log₂(l+1)⌉`, `u = (b+16)(κ+1)`, and `E = b+16+4l`.
The original and timeline variants both use the odd modulus `q = 2^K − 1`.

| Quantity | Original | Timeline |
| --- | --- | --- |
| Ring degree `N` | `2^(b+1+4l)` | `2^(b+1+2l+l')` |
| Modulus bit length `K` | `1024 u²` | `8 u E` |
| State and gadget columns | `2K` | `2K` |
| Digit ciphertext field per index, in ring elements | `8K³` | `8K³` |

At fixed width the degree changes from `Θ(κ⁴)` to `Θ(κ² log κ)`, and
the modulus changes from `2^Θ(κ²)` to `2^Θ(κ log κ)`. The binary digit layout
keeps the formula `2K` while the number of columns falls from `Θ(κ²)` to
`Θ(κ log κ)`. See [the dimensions](striped/PE/ExpLUT/Dims.lean) and the
[original word layout](../../AdvancedCryptography/PE/ExpLUT/Words.lean).
Stages 24 through 27 use the same dimensions, so the subsequent gains
in Enc isolate changes to computation.

### The remaining hot loop

The third encryption loop performs `κ · 8K³` short-by-public ring
products. [EncProgram](fft/PE/ExpLUT/EncProgram.lean) stages each input
pair and calls [the transform circuit](timeline/PE/ExpLUT/SweepProgram.lean).
[RunStripeSchedule](fft/PE/ExpLUT/RunStripeSchedule.lean) connects the
scratch banks to the actual circuit store, including the transfers and frame
conditions.

1. [CoeffFFT](striped/PE/ExpLUT/CoeffFFT.lean) and
   [FlatTree](fft/PE/ExpLUT/FlatTree.lean) split a negacyclic product into
   smaller auxiliary products. Each tier stores odd frequencies contiguously.
   The inverse fills even frequencies with zero. The eight-coefficient leaves
   exploit the propagated bound on the short input.
2. [FFTShape](fft/PE/ExpLUT/FFTShape.lean) bounds the common allocation
   by `F = 2^R = Θ_S(κ² (log κ)²)` words. With `r = log₂ N`, a tier
   of degree exponent `d` takes `⌊d/2⌋+1` butterfly rounds and progresses
   to `d-⌊d/2⌋+1`. Summing the round counts telescopes to exactly
   `r-3 + 2⌈log₂(r-2)⌉` in each direction. The circuit uses a public
   padded loop of `r + 2⌈log₂ r⌉` ticks. See
   [FFTTimeline](timeline/PE/ExpLUT/FFTTimeline.lean).
3. At Stage 27 each tick can still scan `R` address bits over all `F`
   words of `K` bits. The product costs `O(R² F K)` and the column loop
   accounts for the leading Enc order. The
   [product law](timeline/PE/ExpLUT/FFTLevel.lean) returns the coefficients
   of `x*y` for any public factor `y` and `cnorm x ≤ 16`.
   [FFTProduct](timeline/PE/ExpLUT/FFTProduct.lean) joins both forward
   passes, the leaf products and the reverse pass.

## NanoClimb provenance

The last five rounds used two isolated Codex workers each, with a frozen
project seed and cached Lean dependencies. Waves 21 and 22 contributed
the word-controlled shift, mirror, fold and final packing. Wave 23 supplied
the negation used by Stage 27 and the stable-selection algebra used in the
stream checkpoint. Waves 24 and 25 contributed the dynamic plane generator,
gap layout, rotation masks and mirror recurrence. The
[round record](evidence/rounds.json) records the submitted fragments and
which checkpoint received their work.

Workers submitted component proofs, so the NanoClimb evaluator retained
the fixed Stage 24 estimate. The table reports the integrated work orders
after local assembly. Achieving a lower score required connecting the
component algorithms to a whole submission.

## Current NAND scoring

Run these commands at the repository root after the standard
[setup](../../README.md#quick-start). The report includes the simulator.
The score selects only the four requested algorithms. [NanoClimb](../nanoclimb/README.md)
uses the same order and cost unit.

```sh
./bin/sigaba circuit cost --project AdvancedCryptography --module PE.ExpLUT \
  --submission AdvancedCryptography.ExpLUT --kappa 128 --json > explut-cost.json
./bin/sigaba circuit score explut-cost.json --order enc,dec,keyGen,setup --json
```

## Checking the archive

The [archive](evidence/archive) keeps the earlier problem, reports and
verdicts, including the [Stage 27 replay](evidence/archive/timeline-verdict.json).
The following check validates the saved reports against a digest of their
paths and contents, compares the two sets of problem sources and checks
the recorded verdicts. It also works in a shallow checkout.

```sh
python3 -B experiments/compact-pe/test_experiment.py Evidence -v
```

The source tests additionally check the manifest, worker records, default
variant, cache reuse and preservation of local edits. They use the base and
overlay sources from commit `da2d80f2090311bde38e3b50afe20055e7a43ed8`
when the local project has changed. This requires that commit in local Git
history. The tests extract the inputs into a temporary directory and leave
the working tree unchanged.

```sh
python3 -B experiments/compact-pe/test_experiment.py -v
```

## Historical source preparation

The [manifest](manifest.json) predates the Circuit migration. The original
preparation and proof replay commands below apply at commit
`da2d80f2090311bde38e3b50afe20055e7a43ed8` with its pinned toolchain.
The files in this directory form successive overlays that replace or add
modules under `PE.ExpLUT`. The problem and checker are shared with the
base project. The [paper equations](compact/PE/ExpLUT/Paper.lean) use the
variant's proved dimension equations for the ring exponent and modulus.

[prepare.py](prepare.py) checks the base and applied overlay hashes in
[manifest.json](manifest.json). It adjusts the two relative Lake paths for
the new location, leaves existing build artifacts in place, and refuses
to overwrite local source changes. Use `--check` to verify the input digest
without writing anything.

```sh
python3 -B experiments/compact-pe/prepare.py --check
p=$(python3 -B experiments/compact-pe/prepare.py) || exit 1
python3 -B python/check_layout.py
python3 -B python/check_layout.py --project "$p"
lake build
lake -d AssumptionLedger build
(cd "$p" && lake build PE.ExpLUT)
```

Use the same project and its incremental Lake cache for development.
For a selected submission the following command checks the problem,
ledger and replay. Sigaba manages its own isolated verification work.

```sh
./bin/sigaba verify --project "$p" --module PE.ExpLUT \
  --theorem AdvancedCryptography.ExpLUT --ledger --json \
  --against experiments/compact-pe/evidence/problem.json \
  --jobs 12 --timeout 21600
```

## Separate research checkpoints

- `prepare.py streams` adds 18 standalone modules to the Stage 27 project.
  These were checked against cached Stage 27 dependencies before the rename. The
  [stable routing machine](streams/PE/ExpLUT/StableComponent.lean) uses seven
  tapes with step bound `3 F K + 2` for five input streams. The
  [word semantics](streams/PE/ExpLUT/StableWords.lean) and
  [circuit call](streams/PE/ExpLUT/FastRoute.lean) are proved.
  [FastToggle](streams/PE/ExpLUT/FastToggle.lean),
  [FastRotation](streams/PE/ExpLUT/FastRotation.lean),
  [FastScalar](streams/PE/ExpLUT/FastScalar.lean) and
  [FastMirror](streams/PE/ExpLUT/FastMirror.lean) are the four build
  targets covering the dependency closure. The standalone rotation-mask
  generator has exact work `17K + R(20K+1) + F(46K+3)`. The next open step
  is to schedule the masked moves across all tiers and connect them to the
  encryption circuit. The target of `O(R F K)` per product is unverified.
- `prepare.py wide` preserves a different experiment with
  [wider digits](wide/PE/ExpLUT/WideParams.lean) of `E` bits and
  `τ = 8u`. Its column count is `2τ = 16u`. Omitting a reconstructible
  row reduces a digit field to `4τ³` ring elements, a factor of `2E³`
  relative to `8K³`. [PackedSizes](wide/PE/ExpLUT/PackedSizes.lean)
  counts all the other fields separately. The factor applies to a digit
  field only. [WideCorrect](wide/PE/ExpLUT/WideCorrect.lean) and
  [WideAdaptive](wide/PE/ExpLUT/WideAdaptive.lean) cover correctness and
  the adaptive distribution argument. The word-level circuit and timed
  reduction for the packed variant are still open.

Neither set of standalone modules changes the submitted theorem. The work orders
in the table exclude both sets of standalone modules.
