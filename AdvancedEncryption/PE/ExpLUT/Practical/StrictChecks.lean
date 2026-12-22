import PE.ExpLUT.Practical.Strict.Stability
import PE.ExpLUT.Practical.Strict.Draw
import PE.ExpLUT.Practical.Strict.Bottom

namespace AdvancedEncryption.ExpLUT.Practical.Source.Strict
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m d : ℕ}
variable {s γ K L U e t h g b δ : ℝ}

open BlockSampler
variable {N : ℕ} [NeZero p.q]

def columnCost (p : Params) (fee : ℝ) : ℝ :=
  calls p * (1/2^50:ℝ) + (1/2^47 + ((fee + 3*ε/4) + 3*ε))

theorem column_with_fee {fee : ℝ} (hn' : 0 ≤ fee) (I : Input p) (P : Profile p) (sz : Sizes P N) (hd : Domain I P)
    (hc : CloseTo (untruncated (scheme I P)) (Convolution.reference P.gadgetStd I.T)
      (ENNReal.ofReal (fee)))
    (hf : P.gadget.f = 64) (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e)
    (hn : p.n*p.tau ≤ 2^20) (hs : Surrogate P) (D : Tables p) (ht : DrawBounds I P D) :
    CloseTo (FiniteSampler.column I P D).law ((ideal I P.ok).map some)
      (ENNReal.ofReal (columnCost p fee)) := by
  let R := Convolution.projected P
  have h := Gadget.density I R hw hn
  have h' := Gadget.density I P hw hn
  have hb := variance_pos (sigma_pos P)
  have hg := variance_pos P.gadgetPos
  have ha := comparison I P (by rw [← cov_eq]; exact margin_pos hb hd)
    (margin_wide hb hg sz.gadget hd) (by rw [Nat.mul_comm]; omega)
  have hm := target_mass I R h (fun x _ => (ha x).2)
  have hi := ideal_tv I (R.reference I.T) (gadgetBase (scheme I P)) (targetBase p)
    (gadget_nonempty (scheme I P)) (target_nonempty I P.ok)
    (by norm_num [ε] : 0 ≤ 3*ε)
    (K := ENNReal.ofReal (1+ε) * Gadget.uniformMass p)
    (fun v => (syndrome_mass I P h' v).2.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num [ε])) _))
    (fun x _ => compare_mass hm (ha x).1)
  have hx : CloseTo (exactStages I P)
      (run I (R.reference I.T) (idealG (gadgetBase (scheme I P)) (gadget_nonempty (scheme I P))))
      (ENNReal.ofReal (fee) + ENNReal.ofReal (3*ε/4)) := by
    exact hc.bind fun y _ =>
      (exactG_tv I P h' (syndrome I y)).map (fun z => y + stack I.T z)
  rw [FiniteSampler.column_law]
  apply ((table_bound I P D ht).trans
    (((canonical_stages I P hs hf hw hn sz.dim).trans (hx.trans hi)).map some)).mono
  unfold columnCost
  rw [ENNReal.ofReal_add (by positivity) (by unfold ε; positivity),
    ENNReal.ofReal_add (by norm_num) (by unfold ε; positivity),
    ENNReal.ofReal_add (by unfold ε; positivity) (by norm_num [ε]),
    ENNReal.ofReal_add hn' (by norm_num [ε])]

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_charge (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (columnCost calendar (avgCost (68/10^9) (85/10^9)))) :=
  column_with_fee (fee := (avgCost (68/10^9) (85/10^9))) (by norm_num [avgCost])
    I _ calendar_sizes (calendar_source_conditions I ha).2.1 (calendar_stability I ha)
    rfl calendar_gpv_width (by decide +kernel) calendar_surrogate _ (draw_bounds I _ calendarInitialized calendar_surrogate calendar_gaussians calendar_checks)

theorem calendar_column (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (1/2^23)) := by
  apply (calendar_charge I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [columnCost, calls, avgCost, ε, Params.mB, calendar])

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict
