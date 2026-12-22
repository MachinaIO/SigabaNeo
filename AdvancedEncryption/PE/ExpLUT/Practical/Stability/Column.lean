import PE.ExpLUT.Practical.Stability.Project

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! End-to-end column bound with a variable perturbation allowance. -/
open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}

open BlockSampler

-- Same mass arithmetic as in ConcreteTV.full_tv.
private theorem compare_mass {u b c t : ℝ≥0∞}
    (hb : ENNReal.ofReal (1-ε) * u ≤ b) (hc : ENNReal.ofReal (1-ε) * t ≤ c) :
    ENNReal.ofReal (1-3*ε) * (t * b⁻¹) ≤ c * (ENNReal.ofReal (1+ε) * u)⁻¹ := by
  refine (mul_le_mul_right (mul_le_mul_right (ENNReal.inv_le_inv.mpr hb) _) _).trans ?_
  refine le_trans ?_ (mul_le_mul_left hc _)
  rw [ENNReal.mul_inv, ENNReal.mul_inv]
  all_goals try exact Or.inl ENNReal.ofReal_ne_top
  all_goals try exact Or.inl (ENNReal.ofReal_pos.mpr (by norm_num [ε])).ne'
  have h : ENNReal.ofReal (1-3*ε) * (ENNReal.ofReal (1-ε))⁻¹ ≤
      ENNReal.ofReal (1-ε) * (ENNReal.ofReal (1+ε))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num [ε]),
      ← ENNReal.ofReal_inv_of_pos (by norm_num [ε]),
      ← ENNReal.ofReal_mul (by norm_num [ε]), ← ENNReal.ofReal_mul (by norm_num [ε])]
    exact ENNReal.ofReal_le_ofReal (by norm_num [ε])
  convert mul_le_mul_left h (t * u⁻¹) using 1 <;> ring

def columnCharge (p : Params) (u : Accuracy) : ℝ :=
  calls p * ε + (1/2^47 + ((charge p u + 3*ε/4) + 3*ε))

variable [NeZero p.q] {N : ℕ} {u : Accuracy}

theorem column (I : Input p) (P : Profile p) (sz : Sizes P N) (hd : Domain I P)
    (B : Transform p) (hc : ErrorBound u I P (perUnit B)) (he : Residual u I P B N)
    (hf : P.gadget.f = 64) (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e)
    (hn : p.n*p.tau ≤ 2^20) (hs : Surrogate P) (D : Tables p) (ht : Trials I P D) :
    CloseTo (FiniteSampler.column I P D).law ((ideal I P.ok).map some)
      (ENNReal.ofReal (columnCharge p u)) := by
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
      (ENNReal.ofReal (charge p u) + ENNReal.ofReal (3*ε/4)) := by
    exact (scaled I P sz hd B hc he).bind fun y _ =>
      (exactG_tv I P h' (syndrome I y)).map (fun z => y + stack I.T z)
  rw [FiniteSampler.column_law]
  have hn' : 0 ≤ charge p u := by
    have := positive u
    have := u.nonneg
    unfold charge
    positivity
  apply ((table_tv I P D ht).trans
    (((canonical_stages I P hs hf hw hn sz.dim).trans (hx.trans hi)).map some)).mono
  unfold columnCharge
  rw [ENNReal.ofReal_add (by unfold ε; positivity) (by unfold ε; positivity),
    ENNReal.ofReal_add (by norm_num) (by unfold ε; positivity),
    ENNReal.ofReal_add (by unfold ε; positivity) (by norm_num [ε]),
    ENNReal.ofReal_add hn' (by norm_num [ε])]

end
end AdvancedEncryption.ExpLUT.Practical.Stability
