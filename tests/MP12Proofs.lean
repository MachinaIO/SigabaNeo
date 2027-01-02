import SigabaNeo.Trusted.Check
import SigabaNeoStd.Lattices.GPU.Trapdoor

/-! Keep the registered entries and both complete finite-tape laws in the
test suite for arbitrary valid layouts and arbitrary initial storage. -/

namespace SigabaNeo.Tests.MP12Proofs

open SigabaNeo.Lattices.GPU.Trapdoor SigabaNeo.Hardware
open SigabaNeo.Lattices.GPU.Trapdoor.Driver
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

example : keyImages =
    [ntt_forwardArt,ntt_inverseArt,transformArt,raw_matrix_mulArt,rootsArt,uniformArt,
     subtractArt,identityArt,normArt] := rfl

example : sampleImages =
    [ntt_forwardArt,ntt_inverseArt,transformArt,raw_matrix_mulArt,whiteArt,public_liftArt,
     liftArt,norm_vArt,decision_firstArt,init_digitsArt,advanceArt,dotArt,
     decision_refillArt,gadgetArt,finishArt] := rfl

variable {s : Shape} {u : Buffers}

theorem trapGen (h : Setup s .key u) (initial : Bank) :
    (Device.controller (trapdoorSampleGPU s u initial)).Correct
      (trapdoorSample h.shape initial) keyImages ∧
    ∀ x, (uniformCoinBytes (8*s.keyWords)).map ((trapdoorSampleGPU s u initial).run x) =
      (trapdoorSample h.shape initial).circuit.law x :=
  ⟨trapdoorSample_device h initial,trapdoorSample_distribution h initial⟩

theorem samplePre (h : Setup s .sample u) (initial : Bank) :
    (Device.controller (preimageSampleGPU h.shape u initial)).Correct
      (preimageSample h.shape initial) sampleImages ∧
    ∀ x, (uniformCoinBytes (8*s.sampleWords)).map ((preimageSampleGPU h.shape u initial).run x) =
      (preimageSample h.shape initial).circuit.law x :=
  ⟨preimageSample_device h initial,preimageSample_distribution h initial⟩

run_cmd do
  for root in [``trapGen,``samplePre,``trapdoorSample_execution,``preimageSample_execution,
      ``Segments.law,``preimageSample_blocks,``resultEnv_injective] do
    for ax in ← Lean.collectAxioms root do
      unless SigabaNeo.Check.standardAxioms.contains ax do
        throwError "{root} depends on {ax}"

end SigabaNeo.Tests.MP12Proofs
