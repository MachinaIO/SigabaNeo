import SigabaNeo.Trusted.Check
import SigabaNeoStd.Lattices.GPU.Runtime.Execution

/-! Keep the exact input, image, result and status of each generic runtime
entry in the regression suite. The separate submission audit covers the
five tiled entries and checks the complete image list against runtime.ptx. -/

namespace SigabaNeo.Tests.GPURuntimeProofs
open SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Lattices.GPU.Runtime.Arithmetic (argument result)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

example : images =
  [matrixAddArt, matrixSubArt, matrixNegArt, matrixScaleArt,
   selectArt, expandSignedArt, matrixMulArt, dotArt,
   multiplyMonomialArt, ringAutomorphismArt, transposeArt, sliceArt,
   concatArt, extractCoefficientArt, liftToConstPolyArt, packPolyCoeffsArt,
   nttArt, projectArt, integersArt, basisArt,
   gadgetDecomposeArt, uniformResidueSampleArt, uniformIntervalSampleArt, cbdSampleArt,
   gaussianSampleArt, windowDotArt, widenAddArt, wideLtArt,
   bitCountArt] := rfl

-- Report an image or result mismatch without unfolding the PTX interpreter.
attribute [local irreducible] Invocation.Correct Sample.Law

theorem coverage :
  (∀ (s : Shape) (x y : ℕ → ℕ), s.Valid → (argument s .add x y).Fits →
    (argument s .add x y).Correct matrixAddArt (result s .add x y)) ∧
  (∀ (s : Shape) (x y : ℕ → ℕ), s.Valid → (argument s .sub x y).Fits →
    (argument s .sub x y).Correct matrixSubArt (result s .sub x y)) ∧
  (∀ (s : Shape) (x y : ℕ → ℕ), s.Valid → (argument s .neg x y).Fits →
    (argument s .neg x y).Correct matrixNegArt (result s .neg x y)) ∧
  (∀ v : Scale.Input, Scale.Valid v → v.call.Fits →
    v.call.Correct matrixScaleArt v.value) ∧
  (∀ v : ExpandSigned.Input, ExpandSigned.Valid v → v.call.Fits →
    v.call.Correct expandSignedArt v.value) ∧
  (∀ (v : MatrixMul.Input) (f : MatrixMul.Form), MatrixMul.Valid v f → (v.call f).Fits →
    (v.call f).Correct matrixMulArt (MatrixMul.value v f)) ∧
  (∀ v : Dot.Input, Dot.Valid v → v.call.Fits →
    v.call.Correct dotArt v.value) ∧
  (∀ v : Monomial.Input, Monomial.Valid v → v.call.Fits →
    v.call.Correct multiplyMonomialArt v.value) ∧
  (∀ v : Automorphism.Input, Automorphism.Valid v → v.call.Fits →
    v.call.Correct ringAutomorphismArt v.value v.status) ∧
  (∀ v : Transpose.Input, Transpose.Valid v → v.call.Fits →
    v.call.Correct transposeArt v.value) ∧
  (∀ v : Slice.Input, Slice.Valid v → v.call.Fits →
    v.call.Correct sliceArt v.value) ∧
  (∀ v : Concat.Input, Concat.Valid v → v.call.Fits →
    v.call.Correct concatArt v.value) ∧
  (∀ v : Extract.Input, Extract.Valid v → v.call.Fits →
    v.call.Correct extractCoefficientArt v.value) ∧
  (∀ v : Lift.Input, Lift.Valid v → v.call.Fits →
    v.call.Correct liftToConstPolyArt v.value) ∧
  (∀ v : Pack.Input, Pack.Valid v → v.call.Fits →
    v.call.Correct packPolyCoeffsArt v.value) ∧
  (∀ v : Ntt.Input, Ntt.Valid v → v.call.Fits →
    v.call.Correct nttArt v.value) ∧
  (∀ v : Project.Input, Project.Valid v → v.call.Fits →
    v.call.Correct projectArt v.value) ∧
  (∀ v : Integers.Input, Integers.Valid v → v.call.Fits →
    v.call.Correct integersArt v.value) ∧
  (∀ v : Basis.Input, Basis.Valid v → v.call.Fits →
    v.call.Correct basisArt v.value) ∧
  (∀ v : Decompose.Input, Decompose.Valid v → v.call.Fits →
    v.call.Correct gadgetDecomposeArt v.value) ∧
  (∀ v : UniformResidue.Input, UniformResidue.Valid v → v.call.Fits →
    v.call.Correct uniformResidueSampleArt v.value (Sample.status v.s.count v.bad)) ∧
  (∀ v : UniformInterval.Input, UniformInterval.Valid v → v.call.Fits →
    v.call.Correct uniformIntervalSampleArt v.value (Sample.status v.fmt.work v.bad)) ∧
  (∀ v : Cbd.Input, Cbd.Valid v → v.call.Fits →
    v.call.Correct cbdSampleArt v.value) ∧
  (∀ v : GaussianSample.Input, GaussianSample.Valid v → v.call.Fits →
    v.call.Correct gaussianSampleArt v.value (Sample.status v.fmt.work v.bad)) ∧
  (∀ v : UniformResidue.Input, UniformResidue.Valid v → v.call.Fits →
    Sample.Law v.call.call v.call.tape.count uniformResidueSampleArt
      (fun x => UniformResidue.Input.reply {v with x := x})) ∧
  (∀ v : UniformInterval.Input, UniformInterval.Valid v → v.call.Fits →
    Sample.Law v.call.call v.call.tape.count uniformIntervalSampleArt
      (fun x => UniformInterval.Input.reply {v with x := x})) ∧
  (∀ v : Cbd.Input, Cbd.Valid v → v.call.Fits →
    Sample.Law v.call.call v.call.tape.count cbdSampleArt
      (fun x => Cbd.Input.reply {v with x := x})) ∧
  (∀ v : GaussianSample.Input, GaussianSample.Valid v → v.call.Fits →
    Sample.Law v.call.call v.call.tape.count gaussianSampleArt
      (fun x => GaussianSample.Input.reply {v with x := x})) :=
  ⟨fun s => Arithmetic.correct s .add,
   fun s => Arithmetic.correct s .sub,
   fun s => Arithmetic.correct s .neg,
   Scale.correct, ExpandSigned.correct, MatrixMul.correct,
   Dot.correct, Monomial.correct, Automorphism.correct,
   Transpose.correct, Slice.correct, Concat.correct,
   Extract.correct, Lift.correct, Pack.correct,
   Ntt.correct, Project.correct, Integers.correct,
   Basis.correct, Decompose.correct, UniformResidue.correct,
   UniformInterval.correct, Cbd.correct, GaussianSample.correct,
   UniformResidue.distribution, UniformInterval.distribution, Cbd.distribution,
   GaussianSample.distribution⟩

/-- Fix the public parameters once, then quantify over arbitrary inputs and tapes. -/
theorem circuits :
  (∀ (s : Shape) (o : Arithmetic.Op) (x y : Words), s.Valid → (argument s o x y).Fits →
    (Arithmetic.operator s o).kernel.Correct (Arithmetic.operator s o).circuit .interleaved) ∧
  (∀ v : Scale.Input, Scale.Valid v → v.call.Fits →
    (Scale.operator v).kernel.Correct (Scale.operator v).circuit .interleaved) ∧
  (∀ v : ExpandSigned.Input, ExpandSigned.Valid v → v.call.Fits →
    (ExpandSigned.operator v).kernel.Correct (ExpandSigned.operator v).circuit .interleaved) ∧
  (∀ (v : MatrixMul.Input) (f : MatrixMul.Form), MatrixMul.Valid v f → (v.call f).Fits →
    (MatrixMul.operator v f).kernel.Correct (MatrixMul.operator v f).circuit .interleaved) ∧
  (∀ v : Dot.Input, Dot.Valid v → v.call.Fits →
    (Dot.operator v).kernel.Correct (Dot.operator v).circuit .interleaved) ∧
  (∀ v : Monomial.Input, Monomial.Valid v → v.call.Fits →
    (Monomial.operator v).kernel.Correct (Monomial.operator v).circuit .interleaved) ∧
  (∀ v : Automorphism.Input, Automorphism.Valid v → v.call.Fits →
    (Automorphism.operator v).kernel.Correct (Automorphism.operator v).circuit .interleaved) ∧
  (∀ v : Transpose.Input, Transpose.Valid v → v.call.Fits →
    (Transpose.operator v).kernel.Correct (Transpose.operator v).circuit .interleaved) ∧
  (∀ v : Slice.Input, Slice.Valid v → v.call.Fits →
    (Slice.operator v).kernel.Correct (Slice.operator v).circuit .interleaved) ∧
  (∀ v : Concat.Input, Concat.Valid v → v.call.Fits →
    (Concat.operator v).kernel.Correct (Concat.operator v).circuit .interleaved) ∧
  (∀ v : Extract.Input, Extract.Valid v → v.call.Fits →
    (Extract.operator v).kernel.Correct (Extract.operator v).circuit .interleaved) ∧
  (∀ v : Lift.Input, Lift.Valid v → v.call.Fits →
    (Lift.operator v).kernel.Correct (Lift.operator v).circuit .interleaved) ∧
  (∀ v : Pack.Input, Pack.Valid v → v.call.Fits →
    (Pack.operator v).kernel.Correct (Pack.operator v).circuit .interleaved) ∧
  (∀ v : Ntt.Input, Ntt.Valid v → v.call.Fits →
    (Ntt.operator v).kernel.Correct (Ntt.operator v).circuit .interleaved) ∧
  (∀ v : Project.Input, Project.Valid v → v.call.Fits →
    (Project.operator v).kernel.Correct (Project.operator v).circuit .interleaved) ∧
  (∀ v : Integers.Input, Integers.Valid v → v.call.Fits →
    (Integers.operator v).kernel.Correct (Integers.operator v).circuit .interleaved) ∧
  (∀ v : Basis.Input, Basis.Valid v → v.call.Fits →
    (Basis.operator v).kernel.Correct (Basis.operator v).circuit .interleaved) ∧
  (∀ v : Decompose.Input, Decompose.Valid v → v.call.Fits →
    (Decompose.operator v).kernel.Correct (Decompose.operator v).circuit .interleaved) ∧
  (∀ v : UniformResidue.Input, UniformResidue.Valid v → v.call.Fits →
    (UniformResidue.sampler v).kernel.Correct (UniformResidue.sampler v).circuit .interleaved) ∧
  (∀ v : UniformInterval.Input, UniformInterval.Valid v → v.call.Fits →
    (UniformInterval.sampler v).kernel.Correct (UniformInterval.sampler v).circuit .interleaved) ∧
  (∀ v : Cbd.Input, Cbd.Valid v → v.call.Fits →
    (Cbd.sampler v).kernel.Correct (Cbd.sampler v).circuit .interleaved) ∧
  (∀ v : GaussianSample.Input, GaussianSample.Valid v → v.call.Fits →
    (GaussianSample.sampler v).kernel.Correct (GaussianSample.sampler v).circuit .interleaved) :=
  ⟨Arithmetic.kernel_correct, Scale.kernel_correct, ExpandSigned.kernel_correct,
   MatrixMul.kernel_correct, Dot.kernel_correct, Monomial.kernel_correct,
   Automorphism.kernel_correct, Transpose.kernel_correct, Slice.kernel_correct,
   Concat.kernel_correct, Extract.kernel_correct, Lift.kernel_correct,
   Pack.kernel_correct, Ntt.kernel_correct, Project.kernel_correct,
   Integers.kernel_correct, Basis.kernel_correct, Decompose.kernel_correct,
   UniformResidue.kernel_correct, UniformInterval.kernel_correct, Cbd.kernel_correct,
   GaussianSample.kernel_correct⟩

open SigabaNeo.Hardware in
theorem circuit_law (s : Sample.Sampler) (h : s.kernel.Correct s.circuit .interleaved) :
    (uniformCoinBytes s.kernel.coinBytes).map (fun b => s.kernel.encode (s.kernel.run .nil b)) =
      (s.circuit.circuit.law .nil).map s.kernel.encode :=
  h.readbackLaw _

run_cmd do
  for thm in [``coverage,``circuits,``circuit_law] do
    for ax in ← Lean.collectAxioms thm do
      unless SigabaNeo.Check.standardAxioms.contains ax do
        throwError "runtime PTX proofs depend on {ax}"

end SigabaNeo.Tests.GPURuntimeProofs
