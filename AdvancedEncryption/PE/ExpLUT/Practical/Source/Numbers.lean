import PE.ExpLUT.Practical.Source.Joint
import PE.ExpLUT.Practical.Source.Transfer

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

structure Config (P : Profile p) (s : ℝ) (u : Accuracy) (N : ℕ) : Prop where
  room : Room P s u N
  details : ∃ (d : ℕ) (e t γ K L R H M : ℝ),
    Table P d e ∧ p.n*e^2 ≤ t^2 ∧ 0 < t ∧ t ≤ 1/1000 ∧
    Scalars P s γ K L ∧ Caps P s K R H M ∧
    4.02*t*(pre P + localCost s K L) + localCost s K L ≤ (N:ℝ)^2*u.d ∧
    1001*((p.mB*p.n:ℕ):ℝ)*(5*LDL.ulp (bits P))^2 +
      1.001*(1.004*p.mB*M^2) ≤ 2*u.c^2

variable {I : Input p} {P : Profile p} {s : ℝ} {u : Accuracy} {N : ℕ}

theorem conditions (h : Config P s u N) (ha : Allowed I.T s)
    (hg : P.grid = 48) (hc : P.seedCut = radius) :
    Domain I P ∧ ErrorBound u I P (perUnit (matrix I P)) ∧ Residual u I P (matrix I P) N := by
  obtain ⟨d,e,t,γ,K,L,R,H,M,ht,hs,hp,hu,c,r,hb,hm⟩ := h.details
  exact ⟨domain h.room.pos ha h.room.dom,
    joint ht hs hp hu hg hc (cap ha ht c r) hm, residual ha c ht hs hp hu hb⟩

theorem total_le (P : Profile p) (γ B : ℝ)
    (h : base P + γ/2 ≤ B^2) (hp : 0 ≤ B) (hg : 0 < γ) (hb : 0 ≤ base P) :
    LDL.totalError p.mBar p.tau (bits P) γ (base P) (alpha P) ≤
    let b := base P + γ/2
    let k := LDL.sizeLimit (γ/2) b
    p.mBar * (p.mBar * ((2+k)*LDL.ulp (bits P)*(2*(k*B)+(2+k))) +
      p.mBar * LDL.error (bits P) (γ/2) b) +
      p.mBar * LDL.inputError p.tau (bits P) (alpha P) := by
  unfold LDL.totalError LDL.residual LDL.rootError
  dsimp only
  have hu : 0 ≤ LDL.ulp (bits P) := by unfold LDL.ulp; positivity
  have hk : 0 ≤ LDL.sizeLimit (γ/2) (base P + γ/2) := by unfold LDL.sizeLimit; positivity
  have hl := Real.sqrt_le_iff.mpr ⟨hp,h⟩
  gcongr

set_option maxRecDepth 6000

def smallFee : Accuracy :=
  ⟨(28/10^11), (74/10^15), by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem small_core (P : Profile p) (hf : bits P = 64) (hs : p.sigma = small.sigma)
    (hr : P.roundingStd = trapdoorStdDev)
    (hg : P.gadgetStd = (1024+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 16) (hm : p.mBar = 126) (hk : p.tau = 21)
    : Scalars P 340 (5*10^10) 0.00468 (1/10^10) ∧ Caps P 340 0.00468 18143000 1559 (316/10^13) := by
  obtain ⟨b,r,x,l⟩ := small_raw P hf hs hr hg
  have hu := total_le P (5*10^10) 1632000 (by rw [b]; norm_num) (by norm_num)
    (by norm_num) (by rw [b]; norm_num)
  have cost : LDL.totalError p.mBar p.tau (bits P) (5*10^10) (base P) (alpha P) ≤ 0.00468 := by
    refine hu.trans ?_
    norm_num [hm,hk,b,l,hf,LDL.error,LDL.inputError,LDL.localError,LDL.sizeLimit,LDL.ulp]
  constructor
  · have hbot : 0 < bottom P := by
      by_contra! hb
      have hz : bottomRoot P = 0 := by
        rw [bottomRoot,root,Nat.floor_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg _)),isqrt_eq]
        simp
      rw [hz] at r
      norm_num at r
    refine ⟨hf,by norm_num,by rw [l];norm_num,hbot,?_,?_,cost,by norm_num,by norm_num,?_,?_,?_,?_⟩
    · norm_num [b,l]
    · norm_num [hm,hk,hf,LDL.Ready,LDL.error,LDL.inputError,LDL.localError,
        LDL.sizeLimit,LDL.ulp,b,l]
    all_goals norm_num [b,r,x,l,pre,variance,hs,hr,hg,small,trapdoorStdDev]
  · constructor <;> norm_num [hm,hk,b,r,x,hf,whiteLoss,hn,LDL.ulp]

theorem small_config (P : Profile p) (hf : bits P = 64) (hs : p.sigma = small.sigma)
    (hr : P.roundingStd = trapdoorStdDev)
    (hg : P.gadgetStd = (1024+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 16) (hm : p.mBar = 126) (hk : p.tau = 21)
    (ht : Table P 3 (4/10^18)) : Config P 340 smallFee 258500 := by
  obtain ⟨a,c⟩ := small_core P hf hs hr hg hn hm hk
  refine ⟨?_,3,(4/10^18),(16/10^18),(5*10^10),0.00468,1/10^10,18143000,1559,(316/10^13),
    ht,by norm_num [hn],by norm_num,by norm_num,a,c,?_,?_⟩
  · constructor <;> norm_num [variance,hs,hg,small,trapdoorStdDev,smallFee]
  · norm_num [pre,localCost,variance,hs,hr,small,trapdoorStdDev,smallFee]
  · norm_num [Params.mB,hm,hk,hn,hf,LDL.ulp,smallFee]

def calendarFee : Accuracy :=
  ⟨(285/10^6), (31/10^10), by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem calendar_core (P : Profile p) (hf : bits P = 64) (hs : p.sigma = calendar.sigma)
    (hr : P.roundingStd = trapdoorStdDev)
    (hg : P.gadgetStd = (4096+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 32768) (hm : p.mBar = 265) (hk : p.tau = 30)
    : Scalars P 21000 (10^15) 1240 (1/10^10) ∧ Caps P 21000 1240 6537000000 115022 (233/10^7) := by
  obtain ⟨b,r,x,l⟩ := calendar_raw P hf hs hr hg
  have hu := total_le P (10^15) 403000000 (by rw [b]; norm_num) (by norm_num)
    (by norm_num) (by rw [b]; norm_num)
  have cost : LDL.totalError p.mBar p.tau (bits P) (10^15) (base P) (alpha P) ≤ 1240 := by
    refine hu.trans ?_
    norm_num [hm,hk,b,l,hf,LDL.error,LDL.inputError,LDL.localError,LDL.sizeLimit,LDL.ulp]
  constructor
  · have hbot : 0 < bottom P := by
      by_contra! hb
      have hz : bottomRoot P = 0 := by
        rw [bottomRoot,root,Nat.floor_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg _)),isqrt_eq]
        simp
      rw [hz] at r
      norm_num at r
    refine ⟨hf,by norm_num,by rw [l];norm_num,hbot,?_,?_,cost,by norm_num,by norm_num,?_,?_,?_,?_⟩
    · norm_num [b,l]
    · norm_num [hm,hk,hf,LDL.Ready,LDL.error,LDL.inputError,LDL.localError,
        LDL.sizeLimit,LDL.ulp,b,l]
    all_goals norm_num [b,r,x,l,pre,variance,hs,hr,hg,calendar,trapdoorStdDev]
  · constructor <;> norm_num [hm,hk,b,r,x,hf,whiteLoss,hn,LDL.ulp]

theorem calendar_config (P : Profile p) (hf : bits P = 64) (hs : p.sigma = calendar.sigma)
    (hr : P.roundingStd = trapdoorStdDev)
    (hg : P.gadgetStd = (4096+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 32768) (hm : p.mBar = 265) (hk : p.tau = 30)
    (ht : Table P 14 (16/10^14)) : Config P 21000 calendarFee 78150000 := by
  obtain ⟨a,c⟩ := calendar_core P hf hs hr hg hn hm hk
  refine ⟨?_,14,(16/10^14),(29/10^12),(10^15),1240,1/10^10,6537000000,115022,(233/10^7),
    ht,by norm_num [hn],by norm_num,by norm_num,a,c,?_,?_⟩
  · constructor <;> norm_num [variance,hs,hg,calendar,trapdoorStdDev,calendarFee]
  · norm_num [pre,localCost,variance,hs,hr,calendar,trapdoorStdDev,calendarFee]
  · norm_num [Params.mB,hm,hk,hn,hf,LDL.ulp,calendarFee]

end
end AdvancedEncryption.ExpLUT.Practical.Source
