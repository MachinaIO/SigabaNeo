import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Controller
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Segments

/-! # PTX execution and joint distribution on every runtime shape -/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open SigabaNeo.Fixed SigabaNeo.Hardware Driver

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {s : Shape} {u : Buffers}

theorem trapdoorSample_execution (h : Setup s .key u) (initial : Bank)
    (x : Env []) (r : BitVec (trapdoorSample h.shape initial).circuit.coins) :
    ((trapdoorSampleGPU s u initial).program x
      (tapeBytes (r.cast (trapdoorSample_coins h.shape initial)).toFin)).Executes
        ((trapdoorSample h.shape initial).circuit.run x r) :=
  (trapdoorSample_correct h initial).execution x r

theorem preimageSample_execution (h : Setup s .sample u) (initial : Bank)
    (x : Env [.uint (keyWidth s),.uint (targetWidth h.shape)])
    (r : BitVec (preimageSample h.shape initial).circuit.coins) :
    ((preimageSampleGPU h.shape u initial).program x
      (tapeBytes (r.cast (preimageSample_coins h.shape initial)).toFin)).Executes
        ((preimageSample h.shape initial).circuit.run x r) :=
  (preimageSample_correct h initial).execution x r

theorem trapdoorSample_distribution (h : Setup s .key u) (initial : Bank) (x : Env []) :
    (uniformCoinBytes (keyCoins s)).map ((trapdoorSampleGPU s u initial).run x) =
      (trapdoorSample h.shape initial).circuit.law x :=
  (trapdoorSample_device h initial).distribution x

theorem preimageSample_distribution (h : Setup s .sample u) (initial : Bank)
    (x : Env [.uint (keyWidth s),.uint (targetWidth h.shape)]) :
    (uniformCoinBytes (sampleCoins s)).map ((preimageSampleGPU h.shape u initial).run x) =
      (preimageSample h.shape initial).circuit.law x :=
  (preimageSample_device h initial).distribution x

/-- The same joint output law with a product of independently supplied
proposal blocks and one online block, including unused blocks. -/
theorem preimageSample_blocks (h : Setup s .sample u) (initial : Bank)
    (x : Env [.uint (keyWidth s),.uint (targetWidth h.shape)]) :
    (Cslib.Probability.PMF.uniformOfFintype (Segments.Blocks s)).map
      (fun b => (preimageSampleGPU h.shape u initial).run x
        (tapeBytes ((Segments.equiv s).symm b))) =
      (preimageSample h.shape initial).circuit.law x := by
  rw [← preimageSample_distribution h initial x,tapeBytes_map,
    ← Cslib.Probability.PMF.uniformOfFintype_map_equiv (Segments.equiv s),PMF.map_comp]
  simp only [Function.comp_def,Equiv.symm_apply_apply,Fixed.law]

/-- An ordinary packed pool is available whenever those live buffers fit.
The arbitrary-placement theorems above do not require this allocator. -/
theorem samplers_correct (v : s.Valid) (key : Fits s .key) (sample : Fits s .sample)
    (initial : Bank) :
    (Device.controller (trapdoorSampleGPU s (pool s .key) initial)).Correct
      (trapdoorSample v initial) keyImages ∧
    (Device.controller (preimageSampleGPU v (pool s .sample) initial)).Correct
      (preimageSample v initial) sampleImages :=
  ⟨trapdoorSample_device (available v key) initial,
    preimageSample_device (available v sample) initial⟩

end SigabaNeo.Lattices.GPU.Trapdoor
