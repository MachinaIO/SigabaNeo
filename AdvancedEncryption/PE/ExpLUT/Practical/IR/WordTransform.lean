import PE.ExpLUT.Practical.IR.WordFold
import PE.ExpLUT.Practical.FastWords.Roots

/-! Proof for every left-to-right prefix of the direct positive odd-power embedding, before the Gram stage. -/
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


open SpectralSampler Source ConcreteSpectral
variable {P : Profile p} {I : Input p} {d : ℕ}

def position (j i : Fin p.n) : ℕ := ((2*j.val+1)*i.val)%(2*p.n)

def spectralWord (d : ℕ) (I : Input p) (j : Fin p.n) (k : Fin p.tau) (a : Fin p.mBar) :=
  FastWords.accumulate FastWords.c0 (fun i : Fin p.n =>
    (FastWords.tableC p.n d (position (p:=p) j i)).scale (FastWords.Q.int (I.T a k i).valMinAbs))
      Finset.univ

theorem Domain.root_rel (o : Domain P I d) (j i : Fin p.n) :
    FastWords.Rel (FastWords.tableC p.n d (position (p:=p) j i)) (P.roots j i) := by
  rw [o.root]
  exact FastWords.table_rel o.depth o.length _

theorem Domain.root_twin (o : Domain P I d) (l : ℕ) :
    Twins (fromPair (rawRoots p.n d l)) (FastWords.tableC p.n d l) := by
  have e := FastWords.table_rel o.depth o.length l
  rw [← raw_roots] at e
  exact ⟨lift_good e.re.good,lift_good e.im.good⟩

theorem Domain.forward (o : Domain P I d) (j : Fin p.n) (k : Fin p.tau) (a : Fin p.mBar) :
    Twins (value (denseSlot P I d j).forward (a.val*p.tau+k.val)) (spectralWord d I j k a) := by
  rw [Slot.forward_value _ (row_limit a k),Slot.transform]
  refine fold_twin _ _ ?_
  intro i
  simp only [denseSlot,Slot.phase]
  rw [coeff_exact I a k i]
  exact (o.root_twin _).scale (lift_int (o.small a k i))

theorem Domain.input_bound (o : Domain P I d) (j : Fin p.n) (k : Fin p.tau) (a : Fin p.mBar)
    (i : Fin p.n) : ‖P.roots j i‖ * |trapRow I.T a k i| ≤ 232000 :=
  (mul_le_mul (o.unit j i) (trap_input I.T o.bound a k i) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

theorem Domain.transform (o : Domain P I d) (j : Fin p.n) (k : Fin p.tau) (a : Fin p.mBar) :
    FastWords.Rel (spectralWord d I j k a) (block I P j k a) := by
  change FastWords.Rel _ (∑ i, LDL.roundC (SpectralSampler.bits P) (P.roots j i * (trapRow I.T a k i:ℂ)))
  rw [o.bits]
  refine FastWords.sum_rel (fun i =>
    (o.root_rel j i).scale (o.trap_int k a i) ((o.input_bound j k a i).trans_lt (by norm_num))) ?_
  intro s
  have ht : (s.card:ℝ) ≤ 32768 := by
    apply le_trans _ o.length_bound
    exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
  apply lt_of_le_of_lt (norm_sum_le _ _)
  apply lt_of_le_of_lt (Finset.sum_le_sum (g:=fun _ => (232001:ℝ)) ?_)
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ht (by norm_num)).trans_lt (by norm_num)
  · intro i _
    apply (round_size _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add (o.input_bound j k a i) le_rfl).trans (by norm_num [LDL.ulp])

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
