import SigabaNeoStd.GPU.Family
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Interface
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Relocate

/-! # Runtime MP12 controllers implementing the fixed subcircuits -/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open SigabaNeo.Fixed SigabaNeo.Hardware Driver

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

noncomputable section

variable {s : Shape} {u : Buffers}

def trapdoorSampleGPU (s : Shape) (u : Buffers) (initial : Bank := blank) :
    Controller [] [.uint (resultWidth s.keyBytes)] where
  coinBytes := keyCoins s
  program _ b := (Key.program s u initial (stream b)).map resultEnv

def preimageSampleGPU (v : s.Valid) (u : Buffers) (initial : Bank := blank) :
    Controller [.uint (keyWidth s),.uint (targetWidth v)] [.uint (resultWidth s.outBytes)] where
  coinBytes := sampleCoins s
  program x b :=
    let B := Driver.input (s:=s) initial (x.get .here).data (x.get (.prev .here)).data
    ((Sampler.sample s (stream b) B).program u).map resultEnv

/-- A complete finite tape. Rejection and exhaustion are observable
outputs, so the statement has no success or normalization hypothesis. -/
theorem trapdoorSample_correct (h : Setup s .key u) (initial : Bank) :
    (trapdoorSampleGPU s u initial).Correct (trapdoorSample h.shape initial) := by
  refine ⟨trapdoorSample_coins h.shape initial,?_⟩
  intro x r
  let a := r.cast (trapdoorSample_coins h.shape initial)
  have c := (Key.correct h initial (stream (tapeBytes a.toFin))).map resultEnv
  refine c.value.trans ?_
  rw [stream_tape,Key.relocate h]
  exact trapdoorSample_refines h.shape initial x r

theorem preimageSample_correct (h : Setup s .sample u) (initial : Bank) :
    (preimageSampleGPU h.shape u initial).Correct (preimageSample h.shape initial) := by
  refine ⟨preimageSample_coins h.shape initial,?_⟩
  intro x r
  let a := r.cast (preimageSample_coins h.shape initial)
  let B := Driver.input (s:=s) initial (x.get .here).data (x.get (.prev .here)).data
  have c := (Sampler.correct h (Sampler.sample s (stream (tapeBytes a.toFin)) B)).map resultEnv
  refine c.value.trans ?_
  rw [stream_tape,Sampler.relocate h]
  exact preimageSample_refines h.shape initial x r

theorem trapdoorSample_device (h : Setup s .key u) (initial : Bank) :
    (Device.controller (trapdoorSampleGPU s u initial)).Correct
      (trapdoorSample h.shape initial) keyImages := by
  refine ⟨trapdoorSample_correct h initial,fun _ b _ => ?_⟩
  exact ⟨by
    change 0 < ((Key.program s u initial (stream b)).map resultEnv).count _
    rw [LaunchPlan.count_map]
    exact Key.positive h initial (stream b),
    ((Key.correct h initial (stream b)).map resultEnv).known⟩

theorem preimageSample_device (h : Setup s .sample u) (initial : Bank) :
    (Device.controller (preimageSampleGPU h.shape u initial)).Correct
      (preimageSample h.shape initial) sampleImages := by
  refine ⟨preimageSample_correct h initial,fun x b _ => ?_⟩
  let B := Driver.input (s:=s) initial (x.get .here).data (x.get (.prev .here)).data
  exact ⟨by
    change 0 < (((Sampler.sample s (stream b) B).program u).map resultEnv).count _
    rw [LaunchPlan.count_map]
    exact Sampler.positive h (stream b) B,
    ((Sampler.correct h (Sampler.sample s (stream b) B)).map resultEnv).known⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor
