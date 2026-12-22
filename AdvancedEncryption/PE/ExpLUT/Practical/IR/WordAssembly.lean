import PE.ExpLUT.Practical.IR.WordTransform
import PE.ExpLUT.Practical.FastWords.Assembly

/-! All physical Gram and Schur entries succeed for admitted direct transforms, including the diagonal imaginary flag. -/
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


open SpectralSampler Source
open scoped ComplexConjugate

def gramWord (d : ℕ) (I : Input p) (j : Fin p.n) (a b : Fin p.mBar) :=
  FastWords.accumulate FastWords.c0
    (fun k => (spectralWord d I j k a).times (spectralWord d I j k b).star) Finset.univ

def inputWord (d : ℕ) (I : Input p) (s : FastWords.Scale) (j : Fin p.n) :
    FastWords.MatC p.mBar := fun a b =>
  (if a = b then FastWords.realC s.b else FastWords.c0).minus ((gramWord d I j a b).scale s.alpha)

variable {P : Profile p} {I : Input p} {d : ℕ} {s : FastWords.Scale}

theorem Domain.triangle (o : Domain P I d) (r : FastWords.ScaleRep s P) (j : Fin p.n) :
    Triangle (gramMatrix (denseSlot P I d j)) 0 (inputWord d I s j) := by
  intro a b _
  let u := denseSlot P I d j
  have h : Twins (value (u.dot (value u.forward) a b)) (gramWord d I j a b) :=
    fold_twin _ _ fun k => (o.forward j k a).product (o.forward j k b).adj
  have hb : FastWords.Good s.b (rawBase P) := FastWords.Rep.good (by rw [read_base o.bits]; exact r.b)
  have ha : FastWords.Good s.alpha (rawAlpha P) :=
    FastWords.Rep.good (by rw [read_alpha o.bits]; exact r.alpha)
  have q : Twins ⟨if a.val = b.val then u.diagonal else zero,zero⟩
      (if a = b then FastWords.realC s.b else FastWords.c0) := by
    by_cases e : a = b
    · subst b; simp only [ite_true]; exact ⟨lift_good hb,lift_zero⟩
    rw [ite_eq_right (mt Fin.ext e),ite_eq_right e]
    exact twin_zero
  rw [Nat.zero_add,Nat.zero_add,gramMatrix,Slot.entry,value_seq,value_seq]
  exact q.minus (h.scale (lift_good ha))

theorem Domain.gram_rel (o : Domain P I d) (j : Fin p.n) (a b : Fin p.mBar) :
    FastWords.Rel (gramWord d I j a b) (gramPrefix (p:=p) (block I P j) a b Finset.univ) := by
  refine FastWords.sum_rel (fun k => (o.transform j k a).small (o.transform j k b).star ?_)
    (fun t => (o.gram j a b t).1.trans (by norm_num))
  rw [Complex.norm_conj]
  exact (mul_le_mul (o.slot j k a) (o.slot j k b) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem Domain.lower (o : Domain P I d) (r : FastWords.ScaleRep s P) (j : Fin p.n) :
    FastWords.Lower (inputWord d I s j) (LDL.assemble 64 (base P) (alpha P) (block I P j)) := by
  intro a b hab
  have u : FastWords.Rel (if a = b then FastWords.realC s.b else FastWords.c0)
      (if a = b then (base P:ℂ) else 0) := by
    split
    · exact FastWords.real_rel r.b
    · exact FastWords.rel0
  obtain ⟨_,hα,hm⟩ := o.gram j a b Finset.univ
  have ht := u.minus ((o.gram_rel j a b).scale r.alpha (hα.trans (by norm_num)))
    (hm.trans (by norm_num))
  unfold inputWord LDL.assemble LDL.mirror
  unfold gramPrefix at ht
  rcases hab.eq_or_lt with e|e
  · subst b
    simp only [ite_true] at ht ⊢
    have hx : ∀ t : ℂ, t.im = 0 → (t.re:ℂ) = t := by
      intro t h
      apply Complex.ext <;> simp [h]
    rw [hx]
    · exact ht
    · simp [LDL.roundC,Complex.im_sum,FastWords.term_im,Source.qzero]
  · simp only [ite_eq_right e.ne',ite_eq_left e] at ht ⊢
    exact ht

theorem Domain.success (o : Domain P I d) (r : FastWords.ScaleRep s P) (j : Fin p.n) :
    Success p.mBar (gramMatrix (denseSlot P I d j)) := by
  apply (o.triangle r j).success (o.lower r j) (o.pivot j)
  intro i
  simp [LDL.assemble,LDL.mirror]

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
