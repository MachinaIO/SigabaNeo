import PE.ExpLUT.Practical.Source.Energy
import PE.ExpLUT.Practical.Source.Translation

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

/-! Separate the shift used for covariance sensitivity from the weaker
lower bound needed for convolution. The latter retains the 63/64 margin. -/

structure Room (P : Profile p) (s : ℝ) (u : Accuracy) (N : ℕ) : Prop where
  pos : 0 < s
  long : 1000 ≤ (N:ℝ)^2
  small : u.d ≤ 1/1001
  dom : 64*variance P.gadgetStd*(1+s^2) ≤ 63*variance p.sigma
  shift : (1+u.d)*(N:ℝ)^2 + variance P.gadgetStd*(1+s^2) ≤ variance p.sigma

variable {u : Accuracy} {s : ℝ} {N : ℕ}

def Op (T : Trap p) (s : ℝ) := ∀ y : Coordinate p → ℝ,
  ((operator T)ᵀ *ᵥ y) ⬝ᵥ ((operator T)ᵀ *ᵥ y) ≤ (1+s^2)*(y ⬝ᵥ y)

theorem op_domain (I : Input p) (P : Profile p) (ha : Op I.T s) (r : Room P s u N) :
    Domain I P := by
  intro y
  exact (mul_le_mul_of_nonneg_left (ha y) (by unfold variance; positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right r.dom (dot_nonneg y))

theorem interval (I : Input p) (P : Profile p) (ha : Op I.T s) (r : Room P s u N)
    {D : BoxGaussian.Shape p} (he : Nearby u D (target I P) N) :
    (Floor D N ∧ Floor (target I P) N) ∧
      ∀ y, quad D y ≤ variance (2*p.sigma) * (y ⬝ᵥ y) := by
  have aux (y : Coordinate p → ℝ) :
      (1+u.d)*(N:ℝ)^2*(y ⬝ᵥ y) ≤ quad (target I P) y ∧
      quad (target I P) y ≤ variance p.sigma*(y ⬝ᵥ y) := by
    rw [target,cov_quad]
    have hg := (variance_pos P.gadgetPos).le
    constructor
    · linarith [mul_le_mul_of_nonneg_right r.shift (dot_nonneg y),
        mul_le_mul_of_nonneg_left (ha y) hg]
    · exact sub_le_self _ (mul_nonneg hg (dot_nonneg _))
  have ep (y : Coordinate p → ℝ) :=
    mul_nonneg u.nonneg (mul_nonneg (sq_nonneg (N:ℝ)) (dot_nonneg y))
  refine ⟨⟨fun y => ?_,fun y => ?_⟩,fun y => ?_⟩
  · linarith [(aux y).1,(abs_le.mp (he y)).1]
  · linarith [(aux y).1,ep y]
  · rw [show variance (2*p.sigma) = 4*variance p.sigma by unfold variance; push_cast; ring]
    linarith [(aux y).1,(aux y).2,(abs_le.mp (he y)).2,
      mul_nonneg (sq_nonneg (N:ℝ)) (dot_nonneg y),mul_nonneg (variance_pos (sigma_pos P)).le (dot_nonneg y)]

variable [NeZero p.q]

def tightCharge (p : Params) (u : Accuracy) : ℝ :=
  (3*u.c/4 + 1/2^96) + (1/2^100 + 0.5011 * ((p.mB*p.n : ℕ) : ℝ) * u.d)

theorem scaled_tight (I : Input p) (P : Profile p) {M : ℕ} (sz : Sizes P M)
    (ha : Op I.T s) (r : Room P s u N) (B : Transform p) (hc : ErrorBound u I P (perUnit B))
    (he : Residual u I P B N) :
    CloseTo (untruncated (scheme I P)) (Convolution.reference P.gadgetStd I.T) (ENNReal.ofReal (tightCharge p u)) := by
  have hd := op_domain I P ha r
  have hp := sigma_pos P
  have ht := P.roundingPos
  have hg := P.gadgetPos
  have hd' := margin_pos (variance_pos hp) hd
  have hr := residual_near I P B N he
  obtain ⟨hf,hu⟩ := interval I P ha r hr
  have hz := seed_wide sz.width (by norm_num [variance, grid]) sz.upper hu
  have hn : Fintype.card (Coordinate p) ≤ 2^24 := by
    simpa [Coordinate, Params.mB] using sz.dim
  have h₁ := center_bound u I P _ sz.grid_eq sz.width sz.dim hc
  have pd := shape_pos (perUnit B) (variance_pos ht) (variance_pos grid_pos)
  have fin := finite_of_upper pd (show 0 < 2*p.sigma by positivity) hu
  have h₂ := linear_tv grid_pos ht _ sz.width hn hz (by simpa [Seed] using sz.dim) fin
  have h₃ := tight_covariance pd hd' hf.1 hf.2 r.long r.small hr fin (weight_finite hp hg hd')
  rw [Convolution.reference_eq hp hg hd']
  apply (h₁.trans ((h₂.trans h₃).map projectCol)).mono
  have cp := positive u
  have dp := u.nonneg
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show Fintype.card (Coordinate p) = p.mB*p.n by simp [Coordinate,Params.mB]]
  exact le_rfl

open BlockSampler

-- Same mass arithmetic as in ConcreteTV.full_tv.
theorem compare_mass {u b c t : ℝ≥0∞}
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

def columnCost (p : Params) (fee : ℝ) : ℝ :=
  calls p * ε + (1/2^47 + ((fee + 3*ε/4) + 3*ε))

theorem column_with_fee {fee : ℝ} (hn' : 0 ≤ fee) (I : Input p) (P : Profile p) (sz : Sizes P N) (hd : Domain I P)
    (hc : CloseTo (untruncated (scheme I P)) (Convolution.reference P.gadgetStd I.T)
      (ENNReal.ofReal (fee)))
    (hf : P.gadget.f = 64) (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e)
    (hn : p.n*p.tau ≤ 2^20) (hs : Surrogate P) (D : Tables p) (ht : Trials I P D) :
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
  apply ((table_tv I P D ht).trans
    (((canonical_stages I P hs hf hw hn sz.dim).trans (hx.trans hi)).map some)).mono
  unfold columnCost
  rw [ENNReal.ofReal_add (by unfold ε; positivity) (by unfold ε; positivity),
    ENNReal.ofReal_add (by norm_num) (by unfold ε; positivity),
    ENNReal.ofReal_add (by unfold ε; positivity) (by norm_num [ε]),
    ENNReal.ofReal_add hn' (by norm_num [ε])]

def tightColumn (p : Params) (u : Accuracy) : ℝ :=
  calls p * ε + (1/2^47 + ((tightCharge p u + 3*ε/4) + 3*ε))

theorem column_tight (I : Input p) (P : Profile p) (sz : Sizes P N) (hd : Domain I P)
    (hc : CloseTo (untruncated (scheme I P)) (Convolution.reference P.gadgetStd I.T)
      (ENNReal.ofReal (tightCharge p u)))
    (hf : P.gadget.f = 64) (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e)
    (hn : p.n*p.tau ≤ 2^20) (hs : Surrogate P) (D : Tables p) (ht : Trials I P D) :
    CloseTo (FiniteSampler.column I P D).law ((ideal I P.ok).map some)
      (ENNReal.ofReal (tightColumn p u)) := by
  have := positive u
  have := u.nonneg
  exact column_with_fee (fee := tightCharge p u) (by unfold tightCharge; positivity)
    I P sz hd hc hf hw hn hs D ht

end
end AdvancedEncryption.ExpLUT.Practical.Source
