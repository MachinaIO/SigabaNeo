import PE.ExpLUT.Practical.CircuitUniformCalibratedFamily
/-! The width of the extension input can be chosen uniformly over any
family with a fixed bound on the bit lengths of step and cutoff.
The raw divisor field is saturated without changing the quotient. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open FinitePE SpectralSampler BlockSampler
open Param (Rotation)
namespace Public
variable (D : Public) (c : D.Certificate)

def calibrated : Calibrated.Request (D.input c) D.fieldWidth :=
  ⟨D.settings,⟨D.input c,le_rfl,rfl,D.table,D.init c,(D.input c).admissible⟩,fun i => D.schedule.weights[i]⟩

def calibratedArgs (j : StageId) := Calibrated.input D.p.tMax (D.calibrated c) (D.schedule.query j)
def calibratedGenerator := Calibrated.generate c.fits (D.init c) D.fieldWidth

def CalibratedOutput (j : StageId) (s : Stage) : Prop :=
  Pipeline Calibrated.encTask (D.calibratedGenerator c) ∧
  Assembler.Implements (D.calibratedGenerator c (D.calibratedArgs c j)) s

theorem exact_calibrated (j : StageId) : D.CalibratedOutput c j (select (D.target c) j) := by
  refine ⟨Calibrated.effective c.fits (D.init c) D.fieldWidth,?_⟩
  have v := Calibrated.implements (t := D.p.tMax) c.fits (D.init c) c.fits
    (D.calibrated c) (D.schedule.query j)
  have e : Calibrated.target (p := D.p) (t := D.p.tMax) c.fits (D.calibrated c) (D.schedule.query j) =
      Depth.target (p := D.p) (t := D.p.tMax) c.fits D.schedule.indexedParams
        (D.header c D.schedule) (D.schedule.query j) := by
    unfold Depth.target header
    rw [Rotation.profile_given]
    rfl
  rw [e] at v
  have align (s : Schedule) :
      Depth.target (p := D.p) (t := D.p.tMax) c.fits s.indexedParams (D.header c s) (s.query j) =
        ExpLUTSaved.Uniform.select (D.specCore c (D.input c).profile (D.init c) s) j := by
    change Variable.target c.fits s.indexedParams (D.header c s) (s.query j) = _
    unfold Variable.target Schedule.query header
    simp only [Rotation.profile_given,StageId.which_mode]
    cases s <;> simp only [Schedule.extra,Schedule.retries,Nat.zero_add] <;> rfl
  have same {P Q : Profile D.p} (z : Initialized P D.table) (y : Initialized Q D.table)
      (h : P = Q) (s : Schedule) : D.specCore c P z s = D.specCore c Q y s := by
    cases h
    rfl
  rw [align,same (D.init c) c.initialized (D.input c).eq] at v
  exact v

end Public
end ExpLUTSaved.Uniform
