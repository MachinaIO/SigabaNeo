import PE.ExpLUT.Practical.IR.WordSummation

/-! Direct transform energy bounds for arbitrary bounded seed words and admitted trapdoors. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open FixedPoint FastTransform

open SpectralSampler Source ConcreteTV ConcreteSpectral
open scoped ComplexConjugate Matrix
variable {P : Profile p} {I : Input p} {d : ℕ} {s γ K L U e : ℝ} {u : Output}


theorem sample_energy (ht : Table P d e) (he : p.n*e^2 ≤ (1/1000:ℝ)^2)
    (hn : (p.n:ℝ) ≤ 32768) (x : Vec p) (hx : ∀ i, |x i| ≤ 24) :
    energy (ft P.roots x) ≤ 10^12 := by
  have hz : x ⬝ᵥ x ≤ 32768 * (24:ℝ)^2 := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun l _ =>
      pow_le_pow_left₀ (abs_nonneg _) (hx l) 2
    simp only [sq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    exact (show x ⬝ᵥ x ≤ p.n * (24:ℝ)^2 by simpa only [dotProduct,sq] using hh).trans
      (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  have pos : 0 < (p.n:ℝ) := by rw [ht.size]; positivity
  have he' := (abs_le.mp (gram_pair ht he (by norm_num) le_rfl x x)).2
  rw [row_dot] at he'
  simp_rw [mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at he'
  have cap : (energy (ft P.roots x))/p.n ≤ 19000000 := by
    unfold energy
    linarith only [hz,he']
  exact ((div_le_iff₀ pos).mp cap).trans ((mul_le_mul_of_nonneg_left hn
    (by norm_num : (0:ℝ) ≤ 19000000)).trans (by norm_num))

theorem seed_energy (ht : Table P d e) (he : p.n*e^2 ≤ (1/1000:ℝ)^2)
    (hf : bits P = 64) (hn : (p.n:ℝ) ≤ 32768) (hs : Surrogate P)
    (z : Seeds P) (i : SpectralSampler.Row p) : energy (white P z i) ≤ 3*10^12 := by
  let x := seedRow P z i
  let v := ft P.roots x
  let w := white P z i
  have err (j : Fin p.n) : ‖w j-v j‖ ≤ 1 := by
    simp only [w,v,white,SpectralSampler.embed,ft,x,seedRow,hf,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => round_tight _ _).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hn (by unfold LDL.ulp;positivity)).trans (by norm_num [LDL.ulp])
  have hw : energy (w-v) ≤ 32768 := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (err j) 2
    exact (show _ ≤ (p.n:ℝ) from hh.trans (by simp)).trans hn
  have hv : energy v ≤ 10^12 := sample_energy ht he hn _ (white_input hs z i)
  have h := en_add (w-v) v
  rw [sub_add_cancel] at h
  change energy w ≤ _
  linarith only [hv,hw,h]

theorem color_energy (c : Scalars P s γ K L) (r : Check P I.T s U)
    (hn : (p.n:ℝ) ≤ 32768) (hm : (p.mB:ℝ) ≤ 295)
    (hb : pre P + localCost s K L ≤ 162000000000000000) (hv : blockCap P ≤ 1)
    (z : Seeds P) (hw : ∀ j, energy (white P z j) ≤ 3*10^12) (i : SpectralSampler.Row p) :
    energy (transformed I P z i) ≤ 10^33 := by
  let w := white P z
  let v := Stability.blocks I P w
  let u := transformed I P z
  have hw' : es w ≤ 295*(3*10^12) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => hw j
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by simpa [SpectralSampler.Row,Params.mB] using hm)
      (by norm_num))
  have hx : es v ≤ 162000000000000000*(295*(3*10^12)) :=
    (forward_energy c r hb (by norm_num) w).trans (mul_le_mul_of_nonneg_left hw' (by norm_num))
  have hu : es (u-v) ≤ 32768*295 := by
    have hh := es_bound (u := u) (v := v) (M := 1) fun i j =>
      (round_block I P z i j).trans hv
    rw [one_pow,mul_one] at hh
    exact hh.trans (mul_le_mul hn hm (Nat.cast_nonneg _) (by norm_num))
  have hh : es u ≤ 2*es (u-v) + 2*es v := by
    conv_lhs => rw [show u = (u-v)+v by abel]
    unfold es
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => en_add _ _
  exact (Finset.single_le_sum (f := fun j => energy (u j))
    (fun _ _ => en_pos _) (Finset.mem_univ i)).trans
    (show es u ≤ 10^33 by linarith only [hx,hu,hh])

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
