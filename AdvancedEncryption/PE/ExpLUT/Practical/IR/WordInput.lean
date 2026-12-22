import PE.ExpLUT.Practical.IR.WordRange

/-! Seed words and direct Fourier input layout for both halves of the sampled column. -/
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


abbrev Row := SpectralSampler.Row

def rowId (i : Row p) : ℕ := (finSumFinEquiv i).val
def samples (P : Profile p) (x : Seeds P) (i : ℕ) : ℤ :=
  if h : i < p.mB*p.n then (x ⟨i,h⟩).valMinAbs else 0

def device (u : Output) (P : Profile p) (x : Seeds P) : Online :=
  ⟨p.mBar,p.tau,p.n,u,samples P x⟩

theorem offset (i : Row p) (k : Fin p.n) :
    (index i k).val = rowId i*p.n+k.val := by
  simp only [index,rowId,finProdFinEquiv_apply_val,Nat.mul_comm,Nat.add_comm]

theorem input_eq (P : Profile p) (x : Seeds P) (i : Row p) (k : Fin p.n) :
    samples P x (rowId i*p.n+k.val) = (x (index i k)).valMinAbs := by
  rw [← offset,samples,dite_eq_left (index i k).isLt]

theorem read_seed (hs : Surrogate P) (x : Seeds P) (i : Row p) (k : Fin p.n) :
    Represents (seed (samples P x (rowId i*p.n+k.val))) (seedRow P x i k) := by
  have eq : decode 64 ((x (index i k)).valMinAbs*2^16) = seedRow P x i k := by
    rw [seedRow,hs.whiteGrid,decode,decode]
    push_cast
    ring
  rw [input_eq,← eq]
  exact Represents.from (by rw [eq];exact (white_input hs x i k).trans_lt (by norm_num))

theorem Prepared.root (w : Prepared P I d u) (o : Domain P I d) (j k : Fin p.n) :
    Reads (u.data.roots (position (p:=p) j k)) (P.roots j k) := by
  rw [w.data]
  exact ⟨_,o.root_twin _,o.root_rel j k⟩

theorem white_term (o : OnlineDomain P I d) (x : Seeds P) (i : Row p) (j k : Fin p.n) :
    ‖P.roots j k‖ * |seedRow P x i k| ≤ 48 :=
  (mul_le_mul (o.unit j k) (white_input o.sur x i k) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

theorem Prepared.read_white (w : Prepared P I d u) (o : OnlineDomain P I d) (x : Seeds P)
    (i : Row p) (j : Fin p.n) :
    Reads (value (device u P x).white (lane p.n j (rowId i))) (white P x i j) := by
  change Reads (value (whites u.data.roots p.mB p.n (samples P x)) _) _
  rw [white_at (show rowId i < p.mB from (finSumFinEquiv i).isLt) j.isLt,whiteAt]
  change Reads _ (∑ k, LDL.roundC (bits P) (P.roots j k * (seedRow P x i k : ℂ)))
  rw [o.bits]
  refine read_all _ _ (fun k => (w.root o.toDomain j k).scale (read_seed o.sur x i k)
    ((white_term o x i j k).trans_lt (by norm_num))) ?_
  intro S
  have ht : (S.card:ℝ) ≤ 32768 := by
    apply le_trans _ o.length_bound
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
  apply lt_of_le_of_lt (norm_sum_le _ _)
  apply lt_of_le_of_lt (Finset.sum_le_sum (g:=fun _ => (49:ℝ)) ?_)
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ht (by norm_num)).trans_lt (by norm_num)
  intro k _
  apply (round_size _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (white_term o x i j k) le_rfl).trans (by norm_num [LDL.ulp])

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
