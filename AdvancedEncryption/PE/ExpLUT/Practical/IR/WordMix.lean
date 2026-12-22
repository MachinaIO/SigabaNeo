import PE.ExpLUT.Practical.IR.WordApplyRange

/-! Cross products, scaled dot products and both halves of factor application. -/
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


theorem row_left (a : Fin p.mBar) : rowId (p:=p) (.inl a) = a.val := rfl
theorem row_right (k : Fin p.tau) : rowId (p:=p) (.inr k) = p.mBar + k.val := by
  simp [rowId,Fin.natAdd]

def inputLane (u : Output) (P : Profile p) (x : Seeds P) (j : Fin p.n) :=
  value (device u P x).white ∘ lane p.n j

variable (w : Prepared P I d u) (o : OnlineDomain P I d)
    (x : Seeds P) (j : Fin p.n) (a : Fin p.mBar)
include w o

theorem Prepared.lower_seed (k : Fin p.tau) :
    Reads (inputLane u P x j (p.mBar + k.val)) (white P x (.inr k) j) := by
  have h := w.read_white o x (.inr k) j
  rw [row_right] at h
  exact h

theorem Prepared.dot :
    Reads (value ((u.atSlot p.mBar p.tau j).crossTerm (inputLane u P x j) a))
      (trapDot I P x j a Finset.univ) := by
  unfold Application.crossTerm
  refine read_all (n:=p.tau) _ _ ?_ (fun S =>
    (trap_safe o x j a S).trans_lt (by norm_num))
  intro k
  exact (Reads.of_clear ((w.slots j).1 k a)).product (w.lower_seed o x j k)
    ((mul_le_mul (o.slot j k a) (o.seed_bound x _ _) (norm_nonneg _) (by norm_num)).trans
      (by norm_num))

theorem Prepared.mix :
    Reads (value (scale .times (value ((u.atSlot p.mBar p.tau j).crossTerm (inputLane u P x j) a))
      u.data.scale.cross)) (mixed I P x j a) := by
  refine (w.dot o x j a).scale ?_ ((mix_safe o x j a).trans_lt (by norm_num))
  rw [w.data,← read_cross o.bits]
  exact Represents.from (by rw [read_cross o.bits];exact o.cross.trans_lt (by norm_num))

theorem Prepared.top :
    Reads (value ((u.atSlot p.mBar p.tau j).top (inputLane u P x j) a))
      (transformed I P x (.inl a) j) := by
  rw [diagonal_sum x j a o.bits,Application.top,value_seq,value_seq]
  refine read_scan (w.mix o x j a) _ _ ?_ (sum_safe o x j a) _ a.isLt
  intro k
  exact (Reads.of_clear ((w.slots j).2 a k)).product (w.read_white o x (.inl k) j)
    ((mul_le_mul (o.factors j a k) (o.seed_bound x _ _) (norm_nonneg _) (by norm_num)).trans
      (by norm_num))

theorem Prepared.bottom (k : Fin p.tau) :
    Reads (value (scale .times (inputLane u P x j (p.mBar+k.val)) u.data.scale.bottom))
      (transformed I P x (.inr k) j) := by
  rw [transformed,o.bits]
  refine (w.lower_seed o x j k).scale ?_ ((mul_le_mul (o.seed_bound x _ _) o.bottom
    (abs_nonneg _) (by norm_num)).trans_lt (by norm_num))
  rw [w.data,← read_bottom o.bits]
  exact Represents.from (by rw [read_bottom o.bits];exact o.bottom.trans_lt (by norm_num))

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
