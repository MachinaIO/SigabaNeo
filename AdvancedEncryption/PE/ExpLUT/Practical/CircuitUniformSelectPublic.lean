import PE.ExpLUT.Practical.CircuitUniformSelectFamily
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

def fieldWidth :=
  max D.schedule.indexedParams.step.size D.schedule.indexedParams.cutoff.size

def settings : Adjustable.Spec D.fieldWidth :=
  ⟨D.schedule.indexedParams,Nat.size_le.mp (by unfold Adjustable.len fieldWidth; omega),
    Nat.size_le.mp (by unfold Adjustable.len fieldWidth; omega)⟩

def requestData : Adjustable.Request (D.input c) D.fieldWidth :=
  ⟨D.header c D.schedule,D.settings⟩

def selectArgs (j : StageId) := Adjustable.input D.p.tMax (D.requestData c) (D.schedule.query j)
def selectGenerator := Adjustable.generate c.fits (D.init c) D.fieldWidth

theorem selectArgs_length (j : StageId) :
    (Adjustable.encTask (D.selectArgs c j)).length =
      2*Adjustable.fields D.fieldWidth+1+
      (2*D.p.tMax+1+(2*((D.p.n*D.p.n)*(2*(2*D.data.bits)))+2*(70*64)+2*(70*64)+
      (D.schedule.extra+D.schedule.retries)+21)) := Adjustable.input_length _ _

private theorem selectAlign (s : Schedule) (j : StageId) :
    Depth.target (p := D.p) (t := D.p.tMax) c.fits s.indexedParams (D.header c s) (s.query j) =
      ExpLUTSaved.Uniform.select (D.specCore c (D.input c).profile (D.init c) s) j := by
  change Variable.target c.fits s.indexedParams (D.header c s) (s.query j) = _
  unfold Variable.target Schedule.query header
  simp only [Rotation.profile_given,StageId.which_mode]
  cases s <;> simp only [Schedule.extra,Schedule.retries,Nat.zero_add] <;> rfl

private theorem selectSame {P Q : Profile D.p} (z : Initialized P D.table) (y : Initialized Q D.table)
    (h : P = Q) (s : Schedule) : D.specCore c P z s = D.specCore c Q y s := by
  cases h
  rfl

def SelectOutput (j : StageId) (s : Stage) : Prop :=
  Pipeline Adjustable.encTask (D.selectGenerator c) ∧
  Assembler.Implements (D.selectGenerator c (D.selectArgs c j)) s

theorem exact_select (j : StageId) : D.SelectOutput c j (select (D.target c) j) := by
  refine ⟨Adjustable.effective c.fits (D.init c) D.fieldWidth,?_⟩
  have v := Adjustable.implements (t := D.p.tMax) c.fits (D.init c) c.fits
    (D.requestData c) (D.schedule.query j)
  change Assembler.Implements _ (Depth.target (p := D.p) (t := D.p.tMax)
    c.fits D.schedule.indexedParams (D.header c D.schedule) (D.schedule.query j)) at v
  rw [D.selectAlign c,D.selectSame c (D.init c) c.initialized (D.input c).eq] at v
  exact v

end Public
end ExpLUTSaved.Uniform
