import PE.ExpLUT.Practical.CircuitUniformInstalled

/-! One controller per arithmetic configuration, independent of
protocol, retry count, stage and program depth. Its input has no
instructions. The raw divisor can be arbitrarily large. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Tables
open Batch Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData Matches)
open BlockSampler SpectralSampler PreimageSampling FinitePE
open RationalTape (Job describe encWork Work)
open Virtual (staged data Certified Charges)
open Portable (RationalCompiler)
variable {p : Params} {P : Profile p} {d k t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)
variable {S : Type} [Finite S] {tapes c e u v : ℕ} {tm : MultiTapeTM tapes Bool S}
  (w : RationalCompiler tm c e u v)

structure Admits (k : ℕ) (s : Schedule) : Prop where
  step : s.indexedParams.step < 2^Adjustable.len k
  cutoff : s.indexedParams.cutoff < 2^Adjustable.len k

def Admits.spec {s : Schedule} (b : Admits k s) : Adjustable.Spec k :=
  ⟨s.indexedParams,b.step,b.cutoff⟩

def baseData : InputData p :=
  ⟨profileData p d,Erased.mk P,by simpa only [Erased.out_mk] using a,
    0,p.mBar,Precision.unconditional _⟩

theorem baseEq : (baseData a).profile = P := (baseData a).eq.trans (Erased.out_mk _)

include z in
theorem ready : Initialized (baseData a).profile factors := by rw [baseEq]; exact z

def board (k : ℕ) := Portable.firmware h (ready z a) k

def request {s : Schedule} (b : Admits k s) : Calibrated.Request (baseData a) k :=
  ⟨b.spec,⟨baseData a,le_rfl,rfl,factors,ready z a,(baseData a).admissible⟩,fun i => s.weights[i]⟩

def payload (p : Params) (d t : ℕ) (s : Schedule) (j : StageId) : Work :=
  (t,RationalTape.constants ((p.betaG+1 : ℚ)*trapdoorStdDev) trapdoorStdDev d s.indexedParams,
     Param.bits Variable.bankPins factors,Param.bits Variable.bankPins (fun i => s.weights[i]),
     s.query j)

def message (p : Params) (d t : ℕ) (s : Schedule) (j : StageId) :=
  encWork (payload p d t s j)

def task (ht : 0 < t) {s : Schedule} (b : Admits k s) (j : StageId) : Job (baseData a) k :=
  ⟨request z a b,((p.betaG+1 : ℚ)*trapdoorStdDev),trapdoorStdDev,d,t,ht,rfl,s.query j⟩

theorem task_payload (ht : 0 < t) {s : Schedule} (b : Admits k s) (j : StageId) :
    (task z a ht b j).args = payload p d t s j := rfl

def answer (k t : ℕ) (s : Schedule) (j : StageId) :=
  RationalTape.generate h (ready z a) k (payload p d t s j)

noncomputable def protocol (ht : 0 < t) (s : Schedule) : Core (Depth.atDepth p t) :=
  let H := Depth.resize h ht
  let Q := Depth.resized H P
  let D := Depth.shifted (generated P factors z) t
  match s with
  | .classical v => FinitePE.core H Q (fun i => v[i]) D
  | .indexed a r => Extension.indexedCore H Q D a r
  | .retry a r => ColumnRetry.core H Q D r a

theorem protocol_eq (ht : 0 < p.tMax) (s : Schedule) :
    protocol h z ht s = wanted h z s := by cases s <;> rfl

private theorem protocol_congr {Q : Profile p} (r : Initialized Q factors)
    (u : Q = P) (ht : 0 < t) (s : Schedule) :
    protocol h r ht s = protocol h z ht s := by cases u; rfl

theorem destination (ht : 0 < t) {s : Schedule} (b : Admits k s) (j : StageId) :
    (task z a ht b j).target h = select (protocol h z ht s) j := by
  have eq : (request z a b).r.profile = P := by
    rw [Calibrated.Setting.profile,Calibrated.Setting.pack_eq]
    exact baseEq a
  rw [←protocol_congr h z (request z a b).r.z eq ht s]
  simp only [Job.target,task,Calibrated.target,Schedule.query,StageId.which_mode]
  cases s <;> simp only [Schedule.extra,Schedule.retries,Nat.zero_add] <;> rfl

end Tables
end ExpLUTSaved.Uniform
