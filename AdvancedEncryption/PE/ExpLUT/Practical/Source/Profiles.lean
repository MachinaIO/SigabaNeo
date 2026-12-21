import PE.ExpLUT.Practical.Source.Size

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

/-- Includes the proof that the auxiliary energy test follows from the spectral hypothesis. -/
structure Verified (P : Profile p) (s U : ℝ) (u : Accuracy) (N : ℕ) : Prop where
  costs : Calibration P s U u N
  check : ∀ T, Admitted P T s → Check P T s U

set_option maxRecDepth 6000

def smallGeneral : Accuracy :=
  ⟨(28/10^11),(103/10^15),by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem small_numbers (P : Profile p) (hf : bits P = 64) (hs : p.sigma = small.sigma)
    (hr : P.roundingStd = trapdoorStdDev) (hg : P.gadgetStd = (1024+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 16) (hm : p.mBar = 126) (hk : p.tau = 21)
    (ht : Table P 3 (4/10^18)) :
    Verified P 340 1600 smallGeneral 227700 := by
  have ht' : p.n*(4/10^18)^2 ≤ ((16/10^18):ℝ)^2 := by norm_num [hn]
  obtain ⟨a,c⟩ := small_core P hf hs hr hg hn hm hk
  obtain ⟨b,_,x,l⟩ := small_raw P hf hs hr hg
  refine ⟨⟨3,(4/10^18),(16/10^18),(5*10^10),0.00468,1/10^10,18143000,1559,(316/10^13),(26/10^15),66000000000,2613000000000,(16/10^14),
    ?_,ht,ht',by norm_num,by norm_num,a,c,?_,?_,?_,?_⟩,?_⟩
  · constructor <;> norm_num [variance,hs,hg,small,trapdoorStdDev,smallGeneral]
  · norm_num [hk,hm,whiteLoss,hf,LDL.ulp,hn]
  · constructor <;> norm_num [b,l,pre,localCost,variance,hs,hr,small,trapdoorStdDev]
  · norm_num [totalCost,frameCost,flipCost,modelCost,localCost,hm,x,variance,hg,
      trapdoorStdDev,smallGeneral]
  · norm_num [Params.mB,hm,hk,hn,hf,LDL.ulp,smallGeneral]
  · intro T r
    exact to_check r ht ht' (by norm_num) (by norm_num [hk,hm,whiteLoss,hf,LDL.ulp,hn])

def calendarGeneral : Accuracy :=
  ⟨(285/10^6),(125/10^10),by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem calendar_numbers (P : Profile p) (hf : bits P = 64) (hs : p.sigma = calendar.sigma)
    (hr : P.roundingStd = trapdoorStdDev) (hg : P.gadgetStd = (4096+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 32768) (hm : p.mBar = 265) (hk : p.tau = 30)
    (ht : Table P 14 (16/10^14)) :
    Verified P 21000 116000 calendarGeneral 78050000 := by
  have ht' : p.n*(16/10^14)^2 ≤ ((29/10^12):ℝ)^2 := by norm_num [hn]
  obtain ⟨a,c⟩ := calendar_core P hf hs hr hg hn hm hk
  obtain ⟨b,_,x,l⟩ := calendar_raw P hf hs hr hg
  refine ⟨⟨14,(16/10^14),(29/10^12),(10^15),1240,1/10^10,6537000000,115022,(233/10^7),(34/10^7),6100000000000000,161300000000000000,(17/10^9),
    ?_,ht,ht',by norm_num,by norm_num,a,c,?_,?_,?_,?_⟩,?_⟩
  · constructor <;> norm_num [variance,hs,hg,calendar,trapdoorStdDev,calendarGeneral]
  · norm_num [hk,hm,whiteLoss,hf,LDL.ulp,hn]
  · constructor <;> norm_num [b,l,pre,localCost,variance,hs,hr,calendar,trapdoorStdDev]
  · norm_num [totalCost,frameCost,flipCost,modelCost,localCost,hm,x,variance,hg,
      trapdoorStdDev,calendarGeneral]
  · norm_num [Params.mB,hm,hk,hn,hf,LDL.ulp,calendarGeneral]
  · intro T r
    exact to_check r ht ht' (by norm_num) (by norm_num [hk,hm,whiteLoss,hf,LDL.ulp,hn])

end
end AdvancedEncryption.ExpLUT.Practical.Source
