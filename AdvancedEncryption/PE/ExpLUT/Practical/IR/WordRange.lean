import PE.ExpLUT.Practical.IR.WordEnergy

/-! Practical ranges for the direct transform, triangular factor and inverse inputs. -/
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


theorem factor_bound (c : Scalars P s γ K L) (r : Check P I.T s U)
    (h : base P + K ≤ 162000000000000000) (j : Fin p.n) (i k : Fin p.mBar) :
    ‖Stability.coeff I P j i k‖ ≤ 500000000 := by
  let x := unitVec i
  have hx : energy x = 1 := en_single _
  have hr : energy (upMatrix I P j *ᵥ x) ≤ base P + K := by
    have he := (abs_le.mp (up_near c r j x)).2
    rw [hx] at he
    linarith [mul_nonneg c.coeff (en_pos (resp (p := p) (block I P j) x))]
  apply le_of_sq_le_sq _ (by norm_num)
  have he := (en_component (upMatrix I P j *ᵥ x) k).trans (hr.trans h)
  exact (show ‖Stability.coeff I P j i k‖^2 ≤ 162000000000000000 by
    simpa [x,unitVec,Matrix.mulVec_single_one,Matrix.col_apply,upMatrix] using he).trans (by norm_num)

structure OnlineDomain (P : Profile p) (I : Input p) (d : ℕ) : Prop extends Domain P I d where
  sur : Surrogate P
  rows : p.mBar ≤ 265
  cols : p.tau ≤ 30
  cross : |SpectralSampler.cross P| ≤ 14
  bottom : |bottomRoot P| ≤ 500000000
  factors : ∀ j i k, ‖Stability.coeff I P j i k‖ ≤ 500000000
  seeds : ∀ x i, energy (white P x i) ≤ 3*10^12
  colors : ∀ x i, energy (transformed I P x i) ≤ 10^33

theorem online_domain (o : Domain P I d) (c : Scalars P s γ K L) (r : Admitted P I.T s)
    (hs : Surrogate P) (ht : Table P d e) (he : p.n*e^2 ≤ (1/1000:ℝ)^2)
    (hm : p.mBar ≤ 265) (hk : p.tau ≤ 30)
    (hb : pre P + localCost s K L ≤ 162000000000000000)
    (hc : base P + K ≤ 162000000000000000)
    (hx : |SpectralSampler.cross P| ≤ 14) (hy : |bottomRoot P| ≤ 500000000) :
    OnlineDomain P I d := by
  have t : Check P I.T s 116000 := ⟨o.bound,r⟩
  have n := o.length_bound
  have m : (p.mB:ℝ) ≤ 295 := by exact_mod_cast (show p.mB ≤ 295 by unfold Params.mB;omega)
  have u := seed_energy ht he o.bits n hs
  refine ⟨o,hs,hm,hk,hx,hy,factor_bound c t hc,u,fun x => color_energy c t n m hb ?_ x (u x)⟩
  rw [blockCap,o.bits]
  have h := mul_le_mul
    (mul_le_mul_of_nonneg_right (show (p.tau:ℝ) ≤ 30 by exact_mod_cast hk)
      (by unfold LDL.ulp;positivity : 0 ≤ 4*LDL.ulp 64))
    hx (abs_nonneg _) (by unfold LDL.ulp;positivity)
  have h' := mul_le_mul_of_nonneg_right (show (p.mBar:ℝ) ≤ 265 by exact_mod_cast hm)
    (by unfold LDL.ulp;positivity : 0 ≤ 4*LDL.ulp 64)
  exact (add_le_add (add_le_add le_rfl h) h').trans (by norm_num [LDL.ulp])

theorem OnlineDomain.seed_bound (o : OnlineDomain P I d) (x : Seeds P)
    (i : SpectralSampler.Row p) (j : Fin p.n) : ‖white P x i j‖ ≤ 1800000 :=
  le_of_sq_le_sq ((en_component (white P x i) j).trans ((o.seeds x i).trans (by norm_num))) (by norm_num)

theorem OnlineDomain.color_bound (o : OnlineDomain P I d) (x : Seeds P)
    (i : SpectralSampler.Row p) (j : Fin p.n) : ‖transformed I P x i j‖ ≤ 4*10^16 :=
  le_of_sq_le_sq ((en_component _ j).trans ((o.colors x i).trans (by norm_num))) (by norm_num)

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
