import PE.ExpLUT.Practical.FastWords.Input
import PE.ExpLUT.Practical.FastWords.Factor
import PE.ExpLUT.Practical.FastWords.Accumulate

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
set_option maxHeartbeats 250000

variable {w : Inputs}

theorem quant_flip (t : ℝ) : quantize 64 (-t) = -quantize 64 t := by
  have hh (x : ℝ) : trunc (-x) = -trunc x := by
    rcases lt_trichotomy x 0 with h|h|h
    · simp [trunc,h.le,h.not_ge]
    · simp [h,trunc]
    · simp [trunc,h.le,h.not_ge]
  simp only [quantize,neg_mul,hh,decode,Int.cast_neg,neg_div]

theorem term_im (x : ℂ) : (LDL.times 64 x (conj x)).im = 0 := by
  simp only [LDL.times,Complex.conj_re,Complex.conj_im,mul_neg,quant_flip]
  rw [mul_comm x.im,neg_add_cancel]

def gram (d : ℕ) (T : Trap p) (j : Fin p.n) (a b : Fin p.mBar) :=
  accumulate c0 (fun k => (trapScratch d T j k a).times (trapScratch d T j k b).star) Finset.univ

theorem gram_rel (c : Config d I P w) (j : Fin p.n) (a b : Fin p.mBar) :
    Rel (gram d I.T j a b) (gramPrefix (p := p) (slots d I.T j) a b Finset.univ) := by
  refine sum_rel (fun k => (scratch_rel c j k a).small (scratch_rel c j k b).star ?_)
    (fun s => (c.bound.gram j a b s).1.trans (by norm_num))
  rw [Complex.norm_conj]
  exact (mul_le_mul (c.bound.slots_packed j k a) (c.bound.slots_packed j k b)
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

def assembly (d : ℕ) (w : Inputs) (T : Trap p) (j : Fin p.n) : MatC p.mBar :=
  fun a b => (if a = b then realC (scales w).b else c0).minus ((gram d T j a b).scale (scales w).alpha)

def matrixAt (d : ℕ) (I : Input p) (P : Profile p) (j : Fin p.n) :=
  LDL.assemble 64 (base P) (alpha P) (slots d I.T j)

theorem assembly_rel (c : Config d I P w) (j : Fin p.n) :
    Lower (assembly d w I.T j) (matrixAt d I P j) := by
  intro a b hab
  have u : Rel (if a = b then realC (scales w).b else c0)
      (if a = b then (base P:ℂ) else 0) := by
    split
    · exact real_rel c.scale.b
    · exact rel0
  obtain ⟨_,hα,hm⟩ := c.bound.gram j a b Finset.univ
  have ht := u.minus ((gram_rel c j a b).scale c.scale.alpha (hα.trans (by norm_num)))
    (hm.trans (by norm_num))
  unfold assembly matrixAt LDL.assemble LDL.mirror
  dsimp only
  unfold gramPrefix at ht
  rcases hab.eq_or_lt with e|e
  · subst b
    simp only [ite_true] at ht ⊢
    have hd : (gramPrefix (p := p) (slots d I.T j) a a Finset.univ).im = 0 := by
      simp [gramPrefix,Complex.im_sum,term_im]
    have hx : ∀ t : ℂ, t.im = 0 → (t.re:ℂ) = t := by
      intro t h
      apply Complex.ext <;> simp [h]
    rw [hx]
    · exact ht
    · simp [LDL.roundC,show (∑ k, LDL.times 64 (slots d I.T j k a)
        (conj (slots d I.T j k a))).im = 0 from hd,Source.qzero]
  · simp only [ite_eq_right e.ne',ite_eq_left e] at ht ⊢
    exact ht

theorem matrix_diag (d : ℕ) (I : Input p) (P : Profile p) (j : Fin p.n) :
    RealDiag (matrixAt d I P j) := by
  intro i
  simp [matrixAt,LDL.assemble,LDL.mirror]

theorem all_steps (c : Config d I P w) (j : Fin p.n) :
    AllSteps (assembly d w I.T j) :=
  (factor_rel (assembly_rel c j) (budget (c.bound.schur j)) (matrix_diag d I P j)).1

def lowerC (d : ℕ) (w : Inputs) (T : Trap p) (j : Fin p.n) :=
  post (eliminate (assembly d w T j))

theorem lower_rel (c : Config d I P w) (j : Fin p.n) (i k : Fin p.mBar) :
    Rel (lowerC d w I.T j i k) (lowerQ d I P j i k) :=
  post_rel (assembly_rel c j) (c.bound.schur j) (matrix_diag d I P j) i k

theorem lower_store (c : Config d I P w) (j : Fin p.n) (i k : Fin p.mBar) :
    storeOK (lowerC d w I.T j i k) :=
  (lower_rel c j i k).store ((c.bound.lower_packed j i k).trans_lt (by norm_num))

def lowerScratch (d : ℕ) (w : Inputs) (T : Trap p) (j : Fin p.n) (i k : Fin p.mBar) :=
  read (write (lowerC d w T j i k))

theorem lower_scratch (c : Config d I P w) (j : Fin p.n) (i k : Fin p.mBar) :
    Rel (lowerScratch d w I.T j i k) (lowerQ d I P j i k) :=
  (lower_rel c j i k).reload (lower_store c j i k)

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
