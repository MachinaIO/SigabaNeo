import SigabaNeoStd.Lattices.Trapdoor.MP12.DoubleCRT
import SigabaNeoStd.Lattices.GPU.Trapdoor.Ballot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Session
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.KeyGeneration
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Sampler
import SigabaNeoStd.Lattices.GPU.Trapdoor.Published
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Views
import SigabaNeoStd.Lattices.GPU.Trapdoor.Wide

/-!
# Gaussian gadget trapdoors on finite CUDA word tapes

`Layout.trapGen_eq` and `Layout.output_eq` give the result on every tape.
`Compiled.Keygen.trapdoor` and `Compiled.Sampler.preimage` compose the PTX
archived launches for the single-prime reference circuit. `Compiled.Keygen.Decoded`
and `Compiled.Sampler.Decoded` check the corresponding images.
The launch contracts assume legal placement, handoff of the indicated
bytes and a prepared key for sampling. The status controls both loops.
`Compiled.Keygen.distribution` and `Compiled.Sampler.distribution` identify
the corresponding laws, including aborts.
`Compiled.Uniform.trapdoor` covers the compiled rejection windows, including
concurrent status updates. `Compiled.Sum.Norm.matrix` covers the row maximum
and conversion of the coefficient buffer. `Compiled.Subtract.trapdoor` and
`Compiled.Finish.preimage` check the output kernels from their input buffers.
`Compiled.Roots.tables` establishes the power, quotient and inverse tables for
both primes and directions. `Compiled.Ntt.forward` and `Compiled.Ntt.inverse` match complete transform grids
to the packed NAND tiles, including their in-place use.
`Compiled.Product.Job.product` relates all limbs and output coordinates of the
raw matrix product to the modular NAND dot product and optional adder.
`Compiled.Digits.Init.vector` and `Compiled.Digits.Advance.vector` relate the
compiled two-prime digit buffers to the 264-bit circuit registers.
`Compiled.Sum.NormV.inner` and `Compiled.Sum.Dot.inner` connect the image
and the two partial-sum arrays to the initial and later circuit products.
`Compiled.Sum.DecisionFirst.fromImage` passes all active partial sums from the
first launch to the next, proves the first status and recovers the
saved accumulator, tail and coins on a tie. `Compiled.Sum.Refill.correct`
connects the saved state and subsequent partials to the next acceptance round.
`Compiled.White.correct` identifies the warp sampler with the proposal
subcircuit, including exhaustion. `Compiled.White.distribution` gives
its exact law on a uniform byte tape. `Compiled.Gadget.correct` connects the
residual, online digits, status and signed lower rows to the circuit.
`Compiled.Correction.correction` covers the one- and two-prime products.
`Compiled.Gadget.distribution` gives the exact joint law of the digit array.
`trapdoorSample_correct` proves the Fixed circuit agrees with the key model on
each tape. `trapdoorSample_law` also decodes the joint key distribution.
`preimageSample_correct` proves the tape identity on generated keys and canonical
targets. `preimageSample_law` recovers the full sample law, including failure.
`preimageSample_stream` gives the same raw output law for on-demand randomness.
`Adaptive.circuits_eq` composes the two circuits using the original key port.
`Layout.key_law`, `Layout.output_distribution` and `Adaptive.close_many`
link little-endian byte tapes and signed output buffers
to the finite laws used by `samplePre_close`, `samplePre_hides` and
the joint simulation for adaptive queries. `Transform.readKey_eq` recovers
the key from the NTT buffers. `Run.check_eq` and `Accumulator.accept_eq`
connect the NTT products and integer test to the acceptance law.
`Double.PTX.read_eq` and `Double.PTX.read_law` cover the PTX numeric comparison
from the scalar sampler's input words to its joint candidate and tie law.
`Run.samplePre` uses the cached product from `Transform.ap_syn` and the
two output blocks from `Recovery.outputCorrection`. See
`Trapdoor/README.md` for the limits of this model.
-/
