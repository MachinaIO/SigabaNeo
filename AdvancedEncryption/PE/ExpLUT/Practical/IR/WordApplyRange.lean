import PE.ExpLUT.Practical.IR.WordInput

/-! Prefix bounds and removal of the mathematical zero terms above the diagonal. -/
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


def trapDot (I : Input p) (P : Profile p) (x : Seeds P) (j : Fin p.n)
    (a : Fin p.mBar) (S : Finset (Fin p.tau)) :=
  ∑ k ∈ S, LDL.times 64 (block I P j k a) (white P x (.inr k) j)

def mixed (I : Input p) (P : Profile p) (x : Seeds P) (j : Fin p.n)
    (a : Fin p.mBar) :=
  LDL.roundC 64 (trapDot I P x j a Finset.univ * SpectralSampler.cross P)

def colorSum (I : Input p) (P : Profile p) (x : Seeds P) (j : Fin p.n)
    (a : Fin p.mBar) (S : Finset (Fin p.mBar)) :=
  mixed I P x j a + ∑ k ∈ S, LDL.times 64 (Stability.coeff I P j a k) (white P x (.inl k) j)

variable (o : OnlineDomain P I d) (x : Seeds P) (j : Fin p.n) (a : Fin p.mBar)

theorem diagonal_sum (hf : bits P = 64) :
    transformed I P x (.inl a) j = colorSum I P x j a (before _ (a.val+1)) := by
  simp only [colorSum,mixed,trapDot,transformed,hf,Stability.coeff,add_right_inj]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k hk h
  have hl : a < k := by
    have e : ¬k.val < a.val+1 := fun h' => h (Finset.mem_filter.mpr ⟨hk,h'⟩)
    omega
  have he := (LDL.unit_lower (bits P)
    (LDL.assemble (bits P) (base P) (alpha P) (block I P j))).2 k a hl
  change (offline I P j).L k a = 0 at he
  simp [he,LDL.scaled,LDL.roundC,LDL.times,qzero]
  rfl

include o

theorem trap_safe (S : Finset (Fin p.tau)) : ‖trapDot I P x j a S‖ ≤ 12*10^11 := by
  refine (prefix_bound (A:=22000) (B:=1800000) (by norm_num) (by norm_num)
    (fun k => block I P j k a) (fun k => white P x (.inr k) j)
    (fun k => o.slot j k a) (fun _ => o.seed_bound x _ _) S).trans ?_
  exact (mul_le_mul_of_nonneg_right (show (p.tau:ℝ) ≤ 30 by exact_mod_cast o.cols)
    (by unfold LDL.ulp;positivity)).trans (by norm_num [LDL.ulp])

theorem mix_safe : ‖trapDot I P x j a Finset.univ‖*|SpectralSampler.cross P| ≤ 17*10^12 :=
  (mul_le_mul (trap_safe o x j a _) o.cross (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem sum_safe (S : Finset (Fin p.mBar)) : ‖colorSum I P x j a S‖ < 2^64 := by
  have he := prefix_bound (A:=500000000) (B:=1800000) (by norm_num) (by norm_num)
    (Stability.coeff I P j a) (fun k => white P x (.inl k) j)
    (o.factors j a) (fun _ => o.seed_bound x _ _) S
  have hu := he.trans (mul_le_mul_of_nonneg_right
    (show (p.mBar:ℝ) ≤ 265 by exact_mod_cast o.rows) (by unfold LDL.ulp;positivity))
  refine (norm_add_le _ _).trans_lt ((add_le_add (round_size _) hu).trans_lt ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (add_le_add (mix_safe o x j a) le_rfl) le_rfl).trans_lt
    (by norm_num [LDL.ulp])

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
