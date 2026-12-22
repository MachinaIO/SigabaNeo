import PE.ExpLUT.Practical.CircuitUniformBillInstances

/-! A complete interface for public integer arrays, including every
schedule and an optional proved precision policy. Default operation
requires no extra hypothesis on the LDL pivots. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open FinitePE SpectralSampler BlockSampler
open Param (Rotation)
namespace Public
variable (D : Public) (c : D.Certificate)

structure Policy where
  threshold : ℕ
  exceptions : ℕ
  safe : Precision.Condition (D.input c).profile threshold exceptions

def conservative : D.Policy c := ⟨0,D.p.mBar,Precision.unconditional _⟩

namespace Policy
variable {D : Public} {c : D.Certificate} (u : D.Policy c)
def layout := (D.input c).tighten u.threshold u.exceptions u.safe
theorem valid : Initialized u.layout.profile D.table := D.init c

def contents : Calibrated.Request u.layout D.fieldWidth :=
  ⟨D.settings,⟨D.input c,le_rfl,rfl,D.table,D.init c,u.safe⟩,fun i => D.schedule.weights[i]⟩

def args (j : StageId) := Calibrated.input D.p.tMax u.contents (D.schedule.query j)
def program (j : StageId) := Calibrated.generate c.fits u.valid D.fieldWidth (u.args j)
def pins (j : StageId) := Wiring.pins u.contents (D.schedule.query j)
def machine (j : StageId) := Wiring.build c.fits u.valid D.fieldWidth D.p.tMax (D.schedule.query j)

theorem working_le :
    u.layout.working ≤ 2^u.exceptions *
      (ExpLUTSaved.KeyNet.matWidth D.p D.data.bits+66+D.p.mBar*(u.threshold+2)) :=
  min_le_left _ _

theorem represents (j : StageId) :
    Calibrated.target (p := D.p) (t := D.p.tMax) c.fits u.contents (D.schedule.query j) =
      select (D.target c) j := by
  have e : Calibrated.target (p := D.p) (t := D.p.tMax) c.fits u.contents (D.schedule.query j) =
      Depth.target (p := D.p) (t := D.p.tMax) c.fits D.schedule.indexedParams
        (D.header c D.schedule) (D.schedule.query j) := by
    unfold Depth.target header
    rw [Rotation.profile_given]
    rfl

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
  rw [e,align,same (D.init c) c.initialized (D.input c).eq]
  rfl

theorem correct (j : StageId) :
    Tables.Result (fun _ => u.machine j) (u.pins j) (u.program j) (select (D.target c) j) := by
  rw [←u.represents]
  exact Wiring.registers (t := D.p.tMax) c.fits u.valid c.fits u.contents (D.schedule.query j)

theorem exact_run (j : StageId) :
    (u.machine j).run (u.pins j) = PMF.pure (u.program j) :=
  (u.correct j).build _ le_rfl

theorem bits (j : StageId) :
    (u.program j).length ≤
      24000*(Wiring.volume c.fits u.valid D.fieldWidth D.p.tMax (D.schedule.query j))^2 :=
  Wiring.total _ _ D.p.tMax u.contents _

theorem clock (j : StageId) :
    (u.machine j).time ≤ (u.program j).length * (2*(u.pins j).length+1) := by
  have h := Wiring.cycles (Portable.shape c.fits u.valid D.fieldWidth)
    (u.args j) (Wiring.pin_length u.contents (D.schedule.query j))
  rw [Portable.shape_eq] at h
  rw [pins,Wiring.pin_length]
  exact h

theorem cost (j : StageId) :
    let q := (u.machine j).time+1
    (u.machine j).cost = (u.machine j).time+6*q*(4+q.size) :=
  congrArg (fun y => (u.machine j).time + y)
    (Wiring.Wired.description (Wiring.compiler (Portable.shape c.fits u.valid D.fieldWidth)
       (D.schedule.query j) D.p.tMax (Wiring.count u.layout D.fieldWidth (D.schedule.query j))))

end Policy

theorem fallback :
    (D.conservative c).layout.working =
    2^D.p.mBar*(ExpLUTSaved.KeyNet.matWidth D.p D.data.bits+66+D.p.mBar*2) :=
  Precision.fallback

end Public
end ExpLUTSaved.Uniform
