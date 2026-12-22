import PE.ExpLUT.Practical.Source.Direction
import PE.ExpLUT.Practical.Source.Limit
import PE.ExpLUT.Practical.Source.Certificate
import PE.ExpLUT.Practical.SharpChecks

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {P : Profile p} {I : Input p} {s γ K L U e t h g b δ : ℝ} {d : ℕ}

set_option maxRecDepth 6000

def smallFinal : Accuracy :=
  ⟨(171/10^13),(94/10^15),by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem small_final_budget : Budget small smallFinal (1614/10^15) := by
  constructor <;> norm_num [smallFinal, smooth, meanLoss, Coordinate, Params.mB, small]

theorem small_estimates (I : Input p) (P : Profile p) (hf : bits P = 64) (hs : p.sigma = small.sigma)
    (hr : P.roundingStd = trapdoorStdDev) (hg : P.gadgetStd = (1024+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 16) (hm : p.mBar = 126) (hk : p.tau = 21)
    (ht : Table P 3 (4/10^18))
    (hmean : RowError P 3 (8/10^18))
    (r : Admitted P I.T 340) (hsu : Surrogate P) :
    Sharp I P smallFinal 227700 := by
  have a := small_numbers P hf hs hr hg hn hm hk ht
  have rc := a.check I.T r
  obtain ⟨bb,_,x,l⟩ := small_raw P hf hs hr hg
  have c := (small_core P hf hs hr hg hn hm hk).1
  have h₀ := embed_error (t := (16/10^18)) (h := (26/10^15)) rc ht (by norm_num [hn])
    (by norm_num [hk,hm,whiteLoss,hf,LDL.ulp,hn])
  have h₁ := improve (h' := (4/10^15)) ht hmean rc h₀ (by norm_num) (by norm_num)
    (by norm_num [hk,hm,whiteLoss,hf,LDL.ulp,hn])
  have room : Room P (340+(4/10^15)+1) smallFinal 227700 := by
    constructor <;> norm_num [variance,hs,hg,small,trapdoorStdDev,smallFinal]
  have op := general_op ht.size rc h₁ (by norm_num) (by norm_num)
  have cmp : Compare P 340 0.00468 (1/10^10) (4/10^15) 66000000000 2613000000000 (145/10^15) := by
    constructor <;> norm_num [bb,l,pre,localCost,variance,hs,hr,small,trapdoorStdDev]
  refine ⟨⟨_,room,op⟩,op_domain I P op room,
    (small_power I P hf hs hr hg hn hm hk ht r hsu).2.2.1,?_⟩
  refine general_residual ht hmean (by norm_num) rc h₁ c cmp ?_
  norm_num [totalCost,frameCost,flipCost,modelCost,localCost,hm,x,variance,hg,
      trapdoorStdDev,smallFinal]

def calendarFinal : Accuracy :=
  ⟨(123/10^7),(243/10^11),by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem calendar_final_budget : Budget calendar calendarFinal (2674/10^9) := by
  constructor <;> norm_num [calendarFinal, smooth, meanLoss, Coordinate, Params.mB, calendar]

theorem calendar_estimates (I : Input p) (P : Profile p) (hf : bits P = 64) (hs : p.sigma = calendar.sigma)
    (hr : P.roundingStd = trapdoorStdDev) (hg : P.gadgetStd = (4096+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 32768) (hm : p.mBar = 265) (hk : p.tau = 30)
    (ht : Table P 14 (16/10^14))
    (hmean : RowError P 14 (154/10^13))
    (r : Admitted P I.T 21000) (hsu : Surrogate P) :
    Sharp I P calendarFinal 78050000 := by
  have a := calendar_numbers P hf hs hr hg hn hm hk ht
  have rc := a.check I.T r
  obtain ⟨bb,_,x,l⟩ := calendar_raw P hf hs hr hg
  have c := (calendar_core P hf hs hr hg hn hm hk).1
  have h₀ := embed_error (t := (29/10^12)) (h := (34/10^7)) rc ht (by norm_num [hn])
    (by norm_num [hk,hm,whiteLoss,hf,LDL.ulp,hn])
  have h₁ := improve (h' := (324/10^9)) ht hmean rc h₀ (by norm_num) (by norm_num)
    (by norm_num [hk,hm,whiteLoss,hf,LDL.ulp,hn])
  have room : Room P (21000+(324/10^9)+1) calendarFinal 78050000 := by
    constructor <;> norm_num [variance,hs,hg,calendar,trapdoorStdDev,calendarFinal]
  have op := general_op ht.size rc h₁ (by norm_num) (by norm_num)
  have cmp : Compare P 21000 1240 (1/10^10) (324/10^9) 6100000000000000 161300000000000000 (158/10^11) := by
    constructor <;> norm_num [bb,l,pre,localCost,variance,hs,hr,calendar,trapdoorStdDev]
  refine ⟨⟨_,room,op⟩,op_domain I P op room,
    (calendar_power I P hf hs hr hg hn hm hk ht r hsu).2.2.1,?_⟩
  refine general_residual ht hmean (by norm_num) rc h₁ c cmp ?_
  norm_num [totalCost,frameCost,flipCost,modelCost,localCost,hm,x,variance,hg,
      trapdoorStdDev,calendarFinal]

end
end AdvancedEncryption.ExpLUT.Practical.Source
