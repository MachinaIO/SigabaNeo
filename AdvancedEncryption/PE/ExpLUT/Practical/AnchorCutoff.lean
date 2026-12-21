import PE.ExpLUT.Practical.IndexedCore
import PE.ExpLUT.Practical.ScalarChecks
import PE.ExpLUT.Practical.GadgetChecks
import SigabaNeoStd.Lattices.Automorphism.Norm

/-! The last KeyGen cutoff operates on assembled coefficients. Its anchor
part can be tested earlier on each raw column. A signed permutation
preserves the inclusive cutoff, even at a centered representative tie. -/
namespace AdvancedEncryption.ExpLUT.Practical.Extension
open SigabaNeo.Lattices Cslib Cslib.Probability Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p : Params}

def boundedColumn (x : Column p) : Prop :=
  ∀ (j : Fin p.mB) (i : Fin p.n), zabs (Fin.addCases x.1 x.2 j i) ≤ p.keyCutoff

def badColumn (p : Params) : Set (Option (Column p)) :=
  {z | ¬ ∃ x, z = some x ∧ boundedColumn x}

theorem layout (h : p.AlgOK) :
    0 < p.mB ∧ p.W*p.mB ≤ p.keyLength ∧ p.generator.Coprime (2*p.n) := by
  obtain ⟨⟨k,hk⟩,_,_,_,_,_,_,_,_,_,_,_,_,hw,⟨d,hd⟩,hc,hc',_⟩ := h
  have hW : 0 < p.W := by rw [hw]; positivity
  refine ⟨by unfold Params.mB; omega, ?_, ?_⟩
  · unfold Params.keyLength
    exact (Nat.mul_le_mul_left p.W (by omega : p.mB ≤
      p.mB + p.mc * p.tau + 1 + p.helperIndices.length * (2 * p.tau))).trans
      (Nat.le_add_right _ _)
  · have hg : p.generator = 1 + 4*d := by
      rw [Params.generator, hd, show 2*(2*p.W*d) = 4*d*p.W from by ring,
        Nat.mul_div_cancel _ hW]
    have ho : p.generator.Coprime 2 :=
      Nat.coprime_two_right.mpr ⟨2*d, by rw [hg]; omega⟩
    rw [hk, ← pow_succ']
    exact ho.pow_right _

theorem group_coprime (h : p.AlgOK) (e : ℕ) : (group p e).Coprime p.n := by
  have hc := Nat.Coprime.pow_left e (layout h).2.2
  apply Nat.Coprime.of_dvd_right (Nat.dvd_mul_left p.n 2)
  rw [group, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
  exact hc.symm

theorem aut_bounded (h : p.AlgOK) (e : ℕ) (x : R p) :
    (∀ i, zabs (autCoeffs p.n (group p e) x i) ≤ p.keyCutoff) ↔
      ∀ i, zabs (x i) ≤ p.keyCutoff := by
  obtain ⟨π,s,hs,he⟩ := autCoeffs_signedPerm (R := ZMod p.q) (group_coprime h e)
  have hz (i) : zabs (autCoeffs p.n (group p e) x (π i)) = zabs (x i) := by
    rw [he]
    rcases hs i with h | h <;> rw [h] <;> simp [zabs_neg]
  constructor
  · intro hu i
    exact (hz i) ▸ hu (π i)
  · intro hu i
    obtain ⟨k,rfl⟩ := π.surjective i
    rw [hz]
    exact hu k

theorem anchor_index_lt (t : Fin p.W) (j : Fin p.mB) :
    p.mB*t.val+j.val < p.W*p.mB := by
  have grow := Nat.mul_le_mul_left p.mB t.isLt
  rw [Nat.mul_succ, Nat.mul_comm p.mB p.W] at grow
  omega

def anchorIndex (h : p.AlgOK) (t : Fin p.W) (j : Fin p.mB) : Fin p.keyLength :=
  ⟨p.mB*t.val+j.val, (anchor_index_lt t j).trans_le (layout h).2.1⟩

theorem anchor_div (h : p.AlgOK) (t : Fin p.W) (j : Fin p.mB) :
    (anchorIndex h t j).val / p.mB = t.val := by
  change (p.mB*t.val+j.val)/p.mB = _
  rw [Nat.mul_add_div (layout h).1, Nat.div_eq_of_lt j.isLt, add_zero]

theorem anchor_mod (h : p.AlgOK) (t : Fin p.W) (j : Fin p.mB) :
    (anchorIndex h t j).val % p.mB = j.val := by
  change (p.mB*t.val+j.val)%p.mB = _
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

theorem assemble_at (h : p.AlgOK) (v : Key p) (a : Fin p.W → Column p)
    (t : Fin p.W) (j : Fin p.mB) :
    assemble v a (anchorIndex h t j) =
      autCoeffs p.n (group p t.val) (Fin.addCases (a t).1 (a t).2 j) := by
  have reach : (anchorIndex h t j).val / p.mB < p.W := (anchor_div h t j) ▸ t.isLt
  rw [assemble, dite_eq_left reach]
  dsimp only
  have row : (⟨_, reach⟩ : Fin p.W) = t := Fin.ext (anchor_div h t j)
  have hj : j.val < p.mBar + p.tau := j.isLt
  rw [row, anchor_div, anchor_mod, atD, dite_eq_left hj]
  rfl

theorem assemble_bounded (h : p.AlgOK) (v : Key p) (a : Fin p.W → Column p)
    (hv : ∀ j i, zabs (v j i) ≤ p.keyCutoff) :
    (∀ j i, zabs (assemble v a j i) ≤ p.keyCutoff) ↔ ∀ t, boundedColumn (a t) := by
  have hm := (layout h).1
  constructor
  · intro ha t j
    have hk := ha (anchorIndex h t j)
    rw [assemble_at] at hk
    exact (aut_bounded h _ _).mp hk
  · intro ha j
    unfold assemble
    split
    · rename_i hj
      apply (aut_bounded h _ _).mpr
      have hi : j.val % p.mB < p.mBar + p.tau := Nat.mod_lt _ hm
      rw [atD, dite_eq_left hi]
      exact ha _ _
    · exact hv j

theorem inflate_bounded (v : Fin (slots p) → ZMod p.q)
    (hv : ∀ i, (v i).valMinAbs.natAbs ≤ p.keyCutoff) :
    ∀ j i, zabs (inflate p v j i) ≤ p.keyCutoff := by
  intro j i
  unfold inflate
  split
  · simp [zabs]
  · exact hv _

private theorem checked_failure (h : p.AlgOK) (v : Key p)
    (hv : ∀ j i, zabs (v j i) ≤ p.keyCutoff) (x : Fin p.W → Option (Column p)) :
    (gather x).bind (checkedKey v) = none ↔ ∃ t, x t ∈ badColumn p := by
  classical
  by_cases he : ∀ i, (x i).isSome
  · let a := fun i => (x i).get (he i)
    have heq : x = fun i => some (a i) := funext fun i => (Option.some_get (he i)).symm
    have hg : gather x = some a := by rw [gather, dite_eq_left he]
    rw [hg, Option.bind_some]
    have hcut := assemble_bounded h v a hv
    unfold zabs at hcut
    simp only [checkedKey, hcut, heq, badColumn, Set.mem_ofPred_eq, Option.some.injEq,
      exists_eq_left']
    split
    · rename_i ht
      simp [ht]
    · rename_i ht
      exact iff_of_true rfl (not_forall.mp ht)
  · have hf : ∃ t, x t = none := by
      push Not at he
      obtain ⟨t,ht⟩ := he
      exact ⟨t, by cases hc : x t <;> simp_all⟩
    rw [gather, dite_eq_right he]
    obtain ⟨t,ht⟩ := hf
    exact iff_of_true rfl ⟨t, by simp [badColumn, ht]⟩

variable (H : Fits p) (P : SpectralSampler.Profile p) (D : Tables p) (F : BP p)
  (K : PK p) (T : Trap p)

theorem finish_event [NeZero p.q] (u : Fin (slots p) → ZMod p.q)
    (hu : ∀ i, (u i).valMinAbs.natAbs ≤ p.keyCutoff) :
    ((BitString.uniformList (gap p)).map (finish H P D F K T u)) none =
      (PMF.pi fun t => output (target K T F (inflate p u) t) P D).toOuterMeasure
        {x | ∃ t, x t ∈ badColumn p} := by
  let v := inflate p u
  have sz : (anchors H P D K T F v).size = gap p := by
    change Fintype.card (Fin p.W) * columnBits p = _
    rw [Fintype.card_fin]
    rfl
  have he : (BitString.uniformList (gap p)).map (finish H P D F K T u) =
      (anchors H P D K T F v).law.map (fun a => a.bind (checkedKey v)) := by
    rw [FiniteSampler.Draw.law, sz, PMF.map_comp]
    rfl
  rw [he, anchors_law, independent, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  apply congrArg (PMF.toOuterMeasure _)
  exact Set.ext fun x => checked_failure H.alg v (inflate_bounded u hu) x

theorem column_union [NeZero p.q] (q : Fin p.W → PMF (Option (Column p)))
    (δ : ℝ≥0∞) (hq : ∀ t, (q t).toOuterMeasure (badColumn p) ≤ δ) :
    (PMF.pi q).toOuterMeasure {x | ∃ t, x t ∈ badColumn p} ≤ (p.W : ℝ≥0∞)*δ := by
  let s := fun t : Fin p.W => (fun x : Fin p.W → Option (Column p) => x t) ⁻¹' badColumn p
  have he : {x : Fin p.W → Option (Column p) | ∃ t, x t ∈ badColumn p} = ⋃ t, s t := by
    ext x
    rw [Set.mem_iUnion]
    rfl
  rw [he]
  refine (MeasureTheory.measure_iUnion_fintype_le _ s).trans ?_
  have hs (t) : (PMF.pi q).toOuterMeasure (s t) ≤ δ := by
    unfold s
    rw [← PMF.toOuterMeasure_map_apply, PMF.pi_map_eval]
    exact hq t
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun t _ => hs t)

theorem five_abort_of_columns [NeZero p.q] {a : Profile} (hm : Matches p a)
    (δ : ℝ≥0∞) (h : ∀ u, (∀ i, (u i : ZMod p.q).valMinAbs.natAbs ≤ p.keyCutoff) →
      ∀ t, (output (target K T F (inflate p u) t) P D).toOuterMeasure (badColumn p) ≤ δ) :
    law H P D F K T a 4 none ≤ ENNReal.ofReal (1/2^128) + p.W * δ := by
  refine five_abort H P D F K T hm _ fun u hu => ?_
  rw [finish_event H P D F K T u hu]
  exact column_union _ _ (h u hu)

#print axioms group_coprime
#print axioms assemble_bounded
#print axioms finish_event
#print axioms five_abort_of_columns
end
end AdvancedEncryption.ExpLUT.Practical.Extension
