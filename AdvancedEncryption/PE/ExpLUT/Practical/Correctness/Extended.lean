import PE.ExpLUT.Practical.Correctness.Contraction

/-! The complete five-block extended ciphertext. The first four blocks use
fresh errors, de-compression errors and the negated secret. Only the
last 2*tau entries use the full evaluation bound. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

def outputStart (p : Params) :=
  p.W * (p.mB + p.mc * p.tau + 1 + p.helperIndices.length * (2 * p.tau))

theorem output_index (p : Params) : p.keyLength - m p = outputStart p :=
  Nat.add_sub_cancel _ _

theorem output_start (p : Params) :
    outputStart p = p.W*p.mB + p.W*p.helperIndices.length*m p + p.W*p.mc*p.tau + p.W := by
  unfold outputStart m
  ring

def prefixBound (p : Params) := dcBound p + p.errorCutoff + 1

def rowDiff (K : PK p) (F : FinitePE.BP p) (C : CT p) (s : Big p) (j : Fin p.keyLength) :=
  pol (extended K F C j) - contract p (S p s) (fun i => (matrix K F).matrix i j)

def messageMask (p : Params) (s : Big p) (j : Fin p.keyLength) : RingOf p :=
  if j.val < outputStart p then 0 else msg p (S p s) (j.val - outputStart p)

def rowError (K : PK p) (F : FinitePE.BP p) (C : CT p) (s : Big p) (z : ℕ)
    (j : Fin p.keyLength) :=
  rowDiff K F C s j + (z : RingOf p) * messageMask p s j

theorem rotated_error (h : p.AlgOK) (s : Big p) (a : ℕ) (ha : a < p.W) (X Y Z : R p)
    (he : cnorm (pol X - pol Y - S p s * pol Z) ≤ dcBound p) :
    cnorm (pol (autCoeffs p.n (group p a) (X-Y)) -
      contract p (S p s) (fun i => if i.val = a then autCoeffs p.n (group p i) Z else 0)) ≤
        dcBound p := by
  rw [contract_single p _ ha (fun j => autCoeffs p.n (group p j) Z),
    pol_aut, pol_sub, pol_aut]
  rw [← cnorm_aut (Extension.group_coprime h a)] at he
  simpa only [act_sub (GeneratedKey.group_odd h a), aut_mul (GeneratedKey.group_odd h a)] using he

theorem identity_error (H : Fits p) (s : Big p) (hs : cnorm (pol s) ≤ 1) {a : ℕ}
    (ha : a < p.W) : cnorm (pol (0 : R p) - contract p (S p s)
      (fun i => if i.val = a then Compact.mono 0 1 else 0)) ≤ 1 := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  rw [pol_zero, zero_sub, cnorm_neg, contract_const p _ ha, pol_mono, map_one, pow_zero,
    mul_one, mul_one, cnorm_aut (Extension.group_coprime H.alg _)]
  exact secret_bound s hs

private theorem fresh_anchor (K : PK p) (x : Attr p) (b : Bool) (s : Big p) (E : CT p)
    {i : ℕ} (hi : i < p.mB) :
    atD (encrypt K x b s E).1 i = negacyclicMul s (atD (K.1 0) i) + atD (K.1 1) i +
      E.1 ⟨i,hi⟩ := by
  simp only [atD, dite_eq_left hi, encrypt]

theorem prefix_error (H : Fits p) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (hs : cnorm (pol s) ≤ 1) (he : Fresh E)
    (F : FinitePE.BP p) (z : ℕ) (c : Fin p.keyLength) (hc : c.val < outputStart p) :
    cnorm (rowError K F (encrypt K x b s E) s z c) ≤ prefixBound p := by
  rw [rowError, messageMask, ite_eq_left hc, mul_zero, add_zero, rowDiff]
  simp only [extended, matrix, output_index, ite_eq_left hc, system, ← show m p = 2*p.tau from rfl]
  have hB := (Extension.layout H.alg).1
  unfold prefixBound
  by_cases h₁ : c.val < p.W*p.mB
  · simp only [ite_eq_left h₁]
    have ha := (Nat.div_lt_iff_lt_mul hB).mpr h₁
    refine (rotated_error H.alg s _ ha _ _ _ ?_).trans (by omega)
    rw [fresh_anchor K x b s E (Nat.mod_lt _ hB)]
    exact down_error H _ _ _ _ hs (he.anchor _)
  simp only [ite_eq_right h₁]
  set j := c.val - p.W*p.mB with ej
  by_cases h₂ : j < p.W*p.helperIndices.length*m p
  · simp only [ite_eq_left h₂]
    exact (helper_row H.alg K x b s E he h₂).trans (by omega)
  simp only [ite_eq_right h₂]
  set d := j - p.W*p.helperIndices.length*m p with ed
  by_cases h₃ : d < p.W*p.mc*p.tau
  · simp only [ite_eq_left h₃]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hmc,hmb,_⟩ := H.alg
    have ht := tau_pos H.alg
    have ha : d/(p.mc*p.tau) < p.W :=
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos hmc ht)).mpr (by rwa [← Nat.mul_assoc])
    have hi : d/p.tau%p.mc < p.mB := (Nat.mod_lt _ hmc).trans_le
      (hmb.trans (Nat.le_add_right _ _))
    refine (rotated_error H.alg s _ ha _ _ _ ?_).trans (by omega)
    rw [fresh_anchor K x b s E hi]
    exact dc_error H _ _ _ _ hs (he.anchor _) _
  have hu : d - p.W*p.mc*p.tau < p.W := by
    rw [output_start] at hc
    omega
  simp only [ite_eq_right h₃, ite_eq_left hu]
  exact (identity_error H s hs hu).trans (by omega)

theorem suffix_error (H : Fits p) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (hs : cnorm (pol s) ≤ 1) (he : Fresh E)
    (F : FinitePE.BP p) (c : Fin p.keyLength) (hc : outputStart p ≤ c.val) :
    cnorm (rowError K F (encrypt K x b s E) s (F.result x) c) ≤ evalBound p := by
  let C := encrypt K x b s E
  let j := c.val - p.W*p.mB
  let d := j - p.W*p.helperIndices.length*m p
  let u := d - p.W*p.mc*p.tau
  have hl := hc
  rw [output_start] at hl
  have h₁ : ¬ c.val < p.W*p.mB := by omega
  have h₂ : ¬ j < p.W*p.helperIndices.length*m p := by omega
  have h₃ : ¬ d < p.W*p.mc*p.tau := by omega
  have h₄ : ¬ u < p.W := by omega
  have h₅ : u-p.W = c.val-outputStart p := by rw [output_start]; omega
  have hj : c.val-outputStart p < m p := by
    have hv : c.val < outputStart p + m p := c.isLt
    omega
  have ha := evaluate_enc H K x b s E hs he F _ hj
  refine le_trans (le_of_eq (congrArg cnorm ?_)) ha
  rw [rowError, messageMask, ite_eq_right (Nat.not_lt.mpr hc), rowDiff]
  simp only [extended, matrix, output_index, ite_eq_right (Nat.not_lt.mpr hc), ite_eq_right h₁]
  rw [ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄, h₅]
  rw [contract_const p _ (W_pos H.alg), group_zero H.alg, aut_one, pol_sub, error, form,
    cache_independent K C F]
  ring

#print axioms rotated_error
#print axioms prefix_error
#print axioms suffix_error
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
