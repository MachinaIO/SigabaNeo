import PE.ExpLUT.Practical.Source.Both
import PE.ExpLUT.Practical.Source.Midpoint
import PE.ExpLUT.Practical.GeneralChecks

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

variable {u v : Accuracy} {N : ℕ} {C : ℝ}

def avgCost (c C : ℝ) := (0.155*c+1/2^96)+(1/2^100+C)
def cost (u : Accuracy) (C : ℝ) := (0.155*u.c+1/2^96)+(1/2^100+C)

structure Budget (p : Params) (u : Accuracy) (C : ℝ) : Prop where
  hd : 0 < u.d
  pos : 0 < C
  high : C ≤ 1
  est : smooth*(1-C^2) + meanLoss u (Coordinate p) ≤ 1

def Sharp (I : Input p) (P : Profile p) (u : Accuracy) (N : ℕ) :=
  (∃ z, Room P z u N ∧ Op I.T z) ∧ Domain I P ∧
    ErrorBound u I P (perUnit (matrix I P)) ∧ Residual u I P (matrix I P) N

theorem sharpen (a : Verified P s U v N) (r : Admitted P I.T s) (hs : Surrogate P)
    (hd : u.d = v.d) (h : ErrorBound u I P (perUnit (matrix I P))) : Sharp I P u N := by
  obtain ⟨⟨z,f,op⟩,d,_,hr⟩ := general_conditions a.costs (a.check _ r) hs.whiteGrid hs.seed
  refine ⟨⟨z,⟨f.pos,f.long,hd ▸ f.small,f.dom,?_⟩,op⟩,d,h,?_⟩
  · rw [hd]; exact f.shift
  · unfold Residual; rw [hd]; exact hr


theorem from_center [NeZero p.q] (I : Input p) (P : Profile p) {M : ℕ} (sz : Sizes P M)
    (h : Sharp I P u N) {c : ℝ} (cp : 0 < c) (a : Budget p u C)
    (h₁ : CloseTo (untruncated (scheme I P))
      ((linearLaw grid_pos P.roundingPos (perUnit (matrix I P))).map projectCol)
      (ENNReal.ofReal (0.155*c) + ENNReal.ofReal (1/2^96))) :
    CloseTo (untruncated (scheme I P)) (Convolution.reference P.gadgetStd I.T)
      (ENNReal.ofReal (avgCost c C)) := by
  obtain ⟨⟨_,r,ha⟩,hd,_,he⟩ := h
  let B := matrix I P
  have hp := sigma_pos P
  have ht := P.roundingPos
  have hg := P.gadgetPos
  have hd' := margin_pos (variance_pos hp) hd
  have hr := residual_near I P B N he
  obtain ⟨hf,hu⟩ := interval I P ha r hr
  have hz := seed_wide sz.width (by norm_num [variance, grid]) sz.upper hu
  have hn : Fintype.card (Coordinate p) ≤ 2^24 := by
    simpa [Coordinate, Params.mB] using sz.dim
  have pd := shape_pos (perUnit B) (variance_pos ht) (variance_pos grid_pos)
  have fin := finite_of_upper pd (show 0 < 2*p.sigma by positivity) hu
  have h₂ := linear_tv grid_pos ht _ sz.width hn hz (by simpa [Seed] using sz.dim) fin
  have h₃ := hellinger pd hd' hf.1 hf.2 hr a.hd r.small r.long hn fin (weight_finite hp hg hd')
    a.pos a.high a.est
  rw [Convolution.reference_eq hp hg hd']
  apply (h₁.trans ((h₂.trans h₃).map projectCol)).mono
  have dp := a.pos
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_rfl

theorem scaled_sharp [NeZero p.q] (I : Input p) (P : Profile p) {M : ℕ} (sz : Sizes P M)
    (h : Sharp I P u N) (w : 20.9 ≤ variance P.roundingStd) (a : Budget p u C) :
    CloseTo (untruncated (scheme I P)) (Convolution.reference P.gadgetStd I.T)
      (ENNReal.ofReal (cost u C)) := by
  exact from_center I P sz h (positive u) a
    (center_sharp u I P _ sz.grid_eq w sz.dim h.2.2.1)

set_option maxRecDepth 6000

def smallSharp : Accuracy :=
  ⟨(171/10^13),(103/10^15),by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem small_budget : Budget small smallSharp (25/10^13) := by
  constructor <;> norm_num [smallSharp, smooth, meanLoss, Coordinate, Params.mB, small]

theorem small_power (I : Input p) (P : Profile p) (hf : bits P = 64) (hs : p.sigma = small.sigma)
    (hr : P.roundingStd = trapdoorStdDev) (hg : P.gadgetStd = (1024+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 16) (hm : p.mBar = 126) (hk : p.tau = 21)
    (ht : Table P 3 (4/10^18))
    (r : Admitted P I.T 340) (hsu : Surrogate P) :
    Sharp I P smallSharp 227700 := by
  have a := small_numbers P hf hs hr hg hn hm hk ht
  have hx := (small_raw P hf hs hr hg).2.2.1
  refine sharpen a r hsu rfl ?_
  refine joint_online (b := 2613000000000) (t := (16/10^18)) (small_core P hf hs hr hg hn hm hk).1
    (a.check _ r) ?_ (by norm_num) ht (by norm_num [hn]) (by norm_num) (by norm_num)
    hsu.whiteGrid hsu.seed ?_
  · norm_num [pre,localCost,variance,hs,hr,small,trapdoorStdDev]
  · norm_num [powerCost,Params.mB,hm,hk,hn,whiteCap,blockCap,hx,LDL.ulp,hf,smallSharp]

def calendarSharp : Accuracy :=
  ⟨(123/10^7),(125/10^10),by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem calendar_budget : Budget calendar calendarSharp (1945/10^8) := by
  constructor <;> norm_num [calendarSharp, smooth, meanLoss, Coordinate, Params.mB, calendar]

theorem calendar_power (I : Input p) (P : Profile p) (hf : bits P = 64) (hs : p.sigma = calendar.sigma)
    (hr : P.roundingStd = trapdoorStdDev) (hg : P.gadgetStd = (4096+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 32768) (hm : p.mBar = 265) (hk : p.tau = 30)
    (ht : Table P 14 (16/10^14))
    (r : Admitted P I.T 21000) (hsu : Surrogate P) :
    Sharp I P calendarSharp 78050000 := by
  have a := calendar_numbers P hf hs hr hg hn hm hk ht
  have hx := (calendar_raw P hf hs hr hg).2.2.1
  refine sharpen a r hsu rfl ?_
  refine joint_online (b := 161300000000000000) (t := (29/10^12)) (calendar_core P hf hs hr hg hn hm hk).1
    (a.check _ r) ?_ (by norm_num) ht (by norm_num [hn]) (by norm_num) (by norm_num)
    hsu.whiteGrid hsu.seed ?_
  · norm_num [pre,localCost,variance,hs,hr,calendar,trapdoorStdDev]
  · norm_num [powerCost,Params.mB,hm,hk,hn,whiteCap,blockCap,hx,LDL.ulp,hf,calendarSharp]

end
end AdvancedEncryption.ExpLUT.Practical.Source
