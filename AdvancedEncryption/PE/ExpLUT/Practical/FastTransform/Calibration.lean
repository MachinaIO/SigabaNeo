import PE.ExpLUT.Practical.FastTransform.Frobenius
import PE.ExpLUT.Practical.FastTransform.Early
import PE.ExpLUT.Practical.FastTransform.Ranges
import PE.ExpLUT.Practical.FastTransform.Response
import PE.ExpLUT.Practical.FastTransform.RMS
import PE.ExpLUT.Practical.FastTransform.Stability
import PE.ExpLUT.Practical.FastTransform.Transfer
import PE.ExpLUT.Practical.Source.Estimates

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
def Complete (d : ℕ) (I : Input p) (P : Profile p) (u : Accuracy) (N : ℕ) :=
  (∃ z, Room P z u N ∧ Op I.T z) ∧ Domain I P ∧
  Error d u I P (perUnit (linearMapQ d I P)) ∧ Residual u I P (linearMapQ d I P) N

def smallAcc : Accuracy := ⟨(20/10^12),(12/10^14),by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem small_trace : Strict.TraceBudget small smallAcc 227700 400 (9/10^13) := by
  constructor <;> norm_num [smallAcc,variance,Coordinate,small,Params.mB,smooth,Strict.traceLoss]

theorem small_estimates (I : Input p) (P : Profile p) (hf : bits P = 64) (hs : p.sigma = small.sigma)
    (hr : P.roundingStd = trapdoorStdDev) (hg : P.gadgetStd = (1024+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 16) (hm : p.mBar = 126) (hk : p.tau = 21)
    (ht : Table P 3 (4/10^18))
    (plan : Plan p 3 (4/10^18))
    (r : Admitted P I.T 340) (hsu : Surrogate P) :
    Complete 3 I P smallAcc 227700 ∧ Ranges 3 I P := by
  have a := small_numbers P hf hs hr hg hn hm hk ht
  have rc := a.check I.T r
  obtain ⟨bb,bot,x,l⟩ := small_raw P hf hs hr hg
  have orig := (small_core P hf hs hr hg hn hm hk).1
  have h₀ := embed_error (t := (16/10^18)) (h := (26/10^15)) rc ht (by norm_num [hn])
    (by norm_num [hk,hm,whiteLoss,hf,LDL.ulp,hn])
  have room : Room P (340+(26/10^15)+1) smallAcc 227700 := by
    constructor <;> norm_num [variance,hs,hg,small,trapdoorStdDev,smallAcc]
  have op := general_op ht.size rc h₀ (by norm_num) (by norm_num)
  have c : Scalars P 340.0001 (5*10^10) 0.00468 (1/10^10) :=
    { orig with gap := by norm_num [bb,l] }
  have cmp : Compare P 340.0001 0.00468 (1/10^10) (32/10^15) 66000000000 2613000000000 (17/10^14) := by
    constructor <;> norm_num [bb,l,pre,localCost,variance,hs,hr,small,trapdoorStdDev]
  obtain ⟨tf,ti⟩ := plan.tables P (by norm_num [fe])
  have sqe : (p.n:ℝ)*fe 3 (4/10^18)^2 ≤ (81/10^18)^2 := by norm_num [hn,fe]
  have rf := row_uniform tf sqe
  have h₁ := transfer (I := I) (h' := 32/10^15) plan rf rc h₀ (by norm_num) (by norm_num)
    (by norm_num [hm,hk,forwardLoss,loss,LDL.ulp])
  have r' := certify (s' := 340.0001) rc h₀ (by norm_num) (by norm_num) h₁ (by norm_num) (by norm_num)
  refine ⟨?_,?_⟩
  swap
  · refine ranges plan (by decide) hsu tf (sqe.trans (by norm_num))
      (by norm_num [hn]) (by omega) (by omega) (by norm_num [forwardLoss,loss,LDL.ulp]) c r'
      (rc.size.trans (by norm_num)) (by norm_num) (by norm_num) (cmp.full.trans (by norm_num))
      ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [blockCap,hf,LDL.ulp,hm,hk,x,l,bb,bot]
  refine ⟨⟨_,room,op⟩,op_domain I P op room,?_,?_⟩
  · refine joint_onlineQ (W := 143/10^20) c r' cmp.full (by norm_num) plan ti sqe
      (by norm_num) (by norm_num) (rms_init plan hsu.whiteGrid hsu.seed (by norm_num [amp,hn,LDL.ulp])) ?_
    norm_num [endLoss,lastLoss,loss,LDL.ulp,Params.mB,hm,hk,hn,blockCap,x,hf,smallAcc]
  · refine general_residualQ tf rf (row_uniform ti sqe) (by norm_num) r' h₁ c cmp ?_
    norm_num [totalCost,frameCost,flipCost,modelCost,localCost,hm,x,variance,hg,
      trapdoorStdDev,smallAcc]

def calendarAcc : Accuracy := ⟨(235/10^9),(149/10^11),by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem calendar_estimates (I : Input p) (P : Profile p) (hf : bits P = 64) (hs : p.sigma = calendar.sigma)
    (hr : P.roundingStd = trapdoorStdDev) (hg : P.gadgetStd = (4096+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 32768) (hm : p.mBar = 265) (hk : p.tau = 30)
    (ht : Table P 14 (16/10^14))
    (plan : Plan p 14 (147/10^15))
    (r : Admitted P I.T 21000) (hsu : Surrogate P) :
    Complete 14 I P calendarAcc 78050000 ∧ Ranges 14 I P ∧
    Frobenius (fastCov I P) (target I P) 78050000 (30/10^15) := by
  have a := calendar_numbers P hf hs hr hg hn hm hk ht
  have rc := a.check I.T r
  obtain ⟨bb,bot,x,l⟩ := calendar_raw P hf hs hr hg
  have orig := (calendar_core P hf hs hr hg hn hm hk).1
  have h₀ := embed_error (t := (29/10^12)) (h := (34/10^7)) rc ht (by norm_num [hn])
    (by norm_num [hk,hm,whiteLoss,hf,LDL.ulp,hn])
  have room : Room P (21000+(34/10^7)+1) calendarAcc 78050000 := by
    constructor <;> norm_num [variance,hs,hg,calendar,trapdoorStdDev,calendarAcc]
  have op := general_op ht.size rc h₀ (by norm_num) (by norm_num)
  have c : Scalars P 21000.001 (10^15) 1240 (1/10^10) :=
    { orig with gap := by norm_num [bb,l] }
  have cmp : Compare P 21000.001 1240 (1/10^10) (492/10^9) 6100000000000000 161300000000000000 (24/10^10) := by
    constructor <;> norm_num [bb,l,pre,localCost,variance,hs,hr,calendar,trapdoorStdDev]
  obtain ⟨tf,ti⟩ := plan.tables P (by norm_num [fe])
  have sqe : (p.n:ℝ)*fe 14 (147/10^15)^2 ≤ (43/10^11)^2 := by norm_num [hn,fe]
  have h₁ := transfer_gain (I := I) (h' := 492/10^9) plan (calendar_gain plan) rc h₀ (by norm_num) (by norm_num)
    (by norm_num [hm,hk,forwardLoss,loss,LDL.ulp])
  have r' := certify (s' := 21000.001) rc h₀ (by norm_num) (by norm_num) h₁ (by norm_num) (by norm_num)
  refine ⟨?_,?_⟩
  swap
  · refine ⟨?_,sum_residual plan hm hk r' h₁ c cmp (by norm_num [x])
      (by norm_num [pre,variance,hr,hs,calendar,trapdoorStdDev])
      (by norm_num [variance,hg,trapdoorStdDev]) rc.size⟩
    refine ranges plan (by decide) hsu tf (sqe.trans (by norm_num))
      (by norm_num [hn]) (by omega) (by omega) (by norm_num [forwardLoss,loss,LDL.ulp]) c r'
      (rc.size.trans (by norm_num)) (by norm_num) (by norm_num) (cmp.full.trans (by norm_num))
      ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [blockCap,hf,LDL.ulp,hm,hk,x,l,bb,bot]
  refine ⟨⟨_,room,op⟩,op_domain I P op room,?_,?_⟩
  · refine joint_onlineQ (W := 478/10^19) c r' cmp.full (by norm_num) plan ti sqe
      (by norm_num) (by norm_num) (rms_initExact plan (early_calendar hn) hsu.whiteGrid hsu.seed (by norm_num [ampExact,tariff,hn,LDL.ulp])) ?_
    norm_num [endLoss,lastLoss,loss,LDL.ulp,Params.mB,hm,hk,hn,blockCap,x,hf,calendarAcc]
  · refine spectral_residual (t := 255/10^14) tf
      (forward_spectral plan (by decide) (by norm_num) (by norm_num [dev]))
      (inverse_spectral plan (by decide) (by norm_num) (by norm_num [dev])) (by norm_num) r' h₁ c cmp ?_
    norm_num [totalCost,frameCost,flipCost,modelCost,localCost,hm,x,variance,hg,
      trapdoorStdDev,calendarAcc]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
