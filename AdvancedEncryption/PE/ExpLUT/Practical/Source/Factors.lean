import PE.ExpLUT.Practical.Source.Check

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

def upMatrix (I : Input p) (P : Profile p) (j : Fin p.n) : CM p.mBar :=
  Matrix.of fun k a => conj (coeff I P j a k)

theorem up_near (c : Scalars P s γ K L) (r : Check P I.T s U) (j : Fin p.n) (x : CV p.mBar) :
    |energy (upMatrix I P j *ᵥ x) -
      (base P * energy x - alpha P * energy (resp (p := p) (block I P j) x))| ≤ K*energy x := by
  let u : Spectrum p := Sum.elim (fun a _ => x a) (fun _ _ => 0)
  have he : energy (upMatrix I P j *ᵥ x) =
      LDL.form (LDL.gram (bits P) (offline I P j)) x := top_energy I P u j
  rw [he]
  have hf := (LDL.trapdoor (bits P) c.coeff c.pos (r.spectrum j) c.gap c.precision).2.2.trans c.cost
  have hx := (form_error (LDL.gram (bits P) (offline I P j))
    (LDL.covariance (base P) (alpha P) (block I P j)) x).trans
      (mul_le_mul_of_nonneg_right hf (en_pos x))
  rw [LDL.covariance_form] at hx
  exact hx

theorem qpos (f : ℕ) (x : ℝ) (h : 0 ≤ x) : 0 ≤ quantize f x := by
  unfold quantize decode trunc
  rw [ite_eq_left (by positivity)]
  have ht := Int.floor_nonneg.mpr (show 0 ≤ x * 2^f by positivity)
  exact div_nonneg (by exact_mod_cast ht) (by positivity)

theorem up_tri (c : Scalars P s γ K L) (r : Check P I.T s U)
    (hg : 0 < g) (hl : g ≤ base P - alpha P*s^2 - K) (hb : base P+K ≤ b)
    (j : Fin p.n) : Tri (upMatrix I P j) g b := by
  have ht := LDL.unit_lower (bits P) (LDL.assemble (bits P) (base P) (alpha P) (block I P j))
  refine ⟨hg,?_,?_,?_,?_⟩
  · intro i k hik
    change conj (coeff I P j k i) = 0
    have h0 : (offline I P j).L i k = 0 := ht.2 i k hik
    rw [coeff,h0,LDL.scaled,zero_mul,show LDL.roundC (bits P) 0 = 0 by
      simp [LDL.roundC,qzero]; rfl, map_zero]
  · intro i
    have h1 : (offline I P j).L i i = 1 := ht.1 i
    let u := root (bits P) ((offline I P j).D i)
    have he : upMatrix I P j i i = (quantize (bits P) u : ℂ) := by
      change conj (coeff I P j i i) = _
      rw [coeff,h1,LDL.scaled,one_mul,← Complex.conj_ofReal (quantize _ _)]
      congr 1
      apply Complex.ext <;> simp [LDL.roundC,u,qzero]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (qpos _ _ (root_nonneg _ _))]
  · intro x
    have hs : energy (resp (p := p) (block I P j) x) ≤ s^2*energy x := r.spectrum j x
    linarith [(abs_le.mp (up_near c r j x)).1, mul_le_mul_of_nonneg_left hs c.coeff,
      mul_le_mul_of_nonneg_right hl (en_pos x)]
  · intro x
    linarith [(abs_le.mp (up_near c r j x)).2, mul_le_mul_of_nonneg_right hb (en_pos x),
      mul_nonneg c.coeff (en_pos (resp (p := p) (block I P j) x))]

def bar (x : CV n) : CV n := fun i => conj (x i)
def barM (A : CM n) : CM n := Matrix.of fun i j => conj (A i j)

theorem bar_mul (A : CM n) (x : CV n) :
    barM A *ᵥ x = bar (A *ᵥ bar x) := by
  funext i; simp [mulVec,dotProduct,barM,bar]

theorem bar_energy (x : CV n) : energy (bar x) = energy x := en_conj _

theorem bar_tri {A : CM n} (a : Tri A g b) : Tri (barM A) g b := by
  refine ⟨a.pos,?_,?_,?_,?_⟩
  · intro i j h; simp [barM,a.upper h]
  · intro i; simp only [barM,Matrix.of_apply,Complex.norm_conj]
    conv_lhs => rw [a.diag i,Complex.conj_ofReal]
  · intro x
    have ht := a.lo (bar x)
    rw [bar_energy] at ht
    rw [bar_mul,bar_energy]
    exact ht
  · intro x
    have ht := a.hi (bar x)
    rw [bar_energy] at ht
    rw [bar_mul,bar_energy]
    exact ht

theorem exact_resp_rev (hn : p.n = 2*2^d) (j : Fin p.n) (T : Trap p) (x : CV p.mBar) :
    resp (p := p) (exactBlock T d j.rev) (bar x) =
    bar (resp (p := p) (exactBlock T d j) x) := by
  funext k; simp [resp,bar,exact_pair hn]

theorem up_ideal (c : Scalars P s γ K L) (r : Check P I.T s U)
    (hr : Embedded P I.T d h) (hs : 0 < s) (hh : 0 < h) (j : Fin p.n) (x : CV p.mBar) :
    |energy (upMatrix I P j *ᵥ x) -
      (base P * energy x - alpha P * energy (resp (p := p) (exactBlock I.T d j) x))| ≤
      (K + alpha P * (2*s*h+h^2))*energy x := by
  have ht := resp_change r hr hs hh j x
  rw [abs_le] at ht
  have hk := up_near c r j x
  change |energy _ - (base P * energy x -
    alpha P * energy (resp (p := p) (viewed P I.T j) x))| ≤ _ at hk
  rw [abs_le] at hk ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left ht.1 c.coeff,
    mul_le_mul_of_nonneg_left ht.2 c.coeff]

theorem up_delta (hn : p.n = 2*2^d) (c : Scalars P s γ K L) (r : Check P I.T s U)
    (hr : Embedded P I.T d h) (hs : 0 < s) (hh : 0 < h)
    (hd : 2*(K + alpha P * (2*s*h+h^2)) ≤ δ*g) (j : Fin p.n) :
    Delta (upMatrix I P j) (barM (upMatrix I P j.rev)) (δ*g) := by
  intro x
  have hx := up_ideal c r hr hs hh j.rev (bar x)
  rw [exact_resp_rev hn,bar_energy,bar_energy] at hx
  rw [bar_mul,bar_energy,abs_le]
  rw [abs_le] at hx
  have hy := abs_le.mp (up_ideal c r hr hs hh j x)
  constructor <;> linarith [mul_le_mul_of_nonneg_right hd (en_pos x)]

end
end AdvancedEncryption.ExpLUT.Practical.Source
