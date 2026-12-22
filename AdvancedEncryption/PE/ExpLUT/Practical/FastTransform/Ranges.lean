import PE.ExpLUT.Practical.FastTransform.Prefix

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

variable {s γ K L U e t h g b δ : ℝ}

structure Ranges (d : ℕ) (I : Input p) (P : Profile p) : Prop where
  trap : ∀ i k, ForwardRange d (fun l => (trapRow I.T i k l:ℂ)) (4*10^9)
  slots_packed : ∀ j k i, ‖slots d I.T j k i‖ ≤ 22000
  gram : ∀ j, GramRange P (slots d I.T j)
  schur : ∀ j, PivotRange (LDL.assemble 64 (base P) (alpha P) (slots d I.T j)) (factorsQ d I P j)
  lower_packed : ∀ j i k, ‖lowerQ d I P j i k‖ ≤ 500000000
  white : ∀ z i, ForwardRange d (fun l => (seedRow P z i l:ℂ)) 800000
  apply : ∀ z, ApplyRange d I P (seedQ d P z)
  finish : ∀ z i, InverseRange d (applyQ d I P (seedQ d P z) i)

theorem ranges (a : Plan p d e) (hd : d ≤ 14) (hs : Surrogate P)
    (ht : Table (pf P d) d (fe d e)) (he : p.n*fe d e^2 ≤ (1/1000:ℝ)^2)
    (hn : (p.n:ℝ) ≤ 32768) (hm : p.mBar ≤ 265) (hk : p.tau ≤ 30) (hr : forwardLoss d ≤ 1)
    (c : Scalars P s γ K L) (r : Cert d I s) (hu : rawEnergy I.T ≤ 116000^2)
    (hγ : 10^10 ≤ γ) (hz : s^2 ≤ 22000^2)
    (hb : pre P + localCost s K L ≤ 162000000000000000) (hv : blockCap P ≤ 1)
    (ha : |alpha P| ≤ 352000000) (hpre : |base P| ≤ 162000000000000000)
    (hc : base P + K ≤ 162000000000000000)
    (hx : |SpectralSampler.cross P| ≤ 14) (hy : |bottomRoot P| ≤ 500000000) :
    Ranges d I P := by
  have hd' : (p.mB:ℝ) ≤ 295 := by exact_mod_cast (show p.mB ≤ 295 by unfold Params.mB;omega)
  refine ⟨trap_range a hd _ hu,slot_size r hz,gram_range r hz hk P hpre ha,
    schur_range c r hm hγ ((le_abs_self _).trans hpre), lower_size c r hc,
    white_range a hd hs,fun z => apply_range c r hc hz hm hk hx hy _ ?_,
    online_range a hd ht he hs hn hd' hr c r hb hv⟩
  exact fun i => (white_range a hd hs z i).2.2


end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
