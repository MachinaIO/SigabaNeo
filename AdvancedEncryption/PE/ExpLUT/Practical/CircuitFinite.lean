import PE.ExpLUT.Practical.CircuitResidueNet

/-! Relate the bit-level draw compiler to the project's exact finite tape maps.
The comparison holds on every list, before taking a distribution. -/
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.BlockSampler
open SigabaNeo.Tape.Reject
namespace ExpLUTSaved.CDT
noncomputable section
set_option maxHeartbeats 1400000
variable (A : Params)

def actual : IntegerTable.Parameters := ⟨A.center,A.sigma,A.factors⟩
theorem weight_actual (z : ℤ) : IntegerTable.weight (actual A) z = weight A z := by
  unfold IntegerTable.weight weight mass runFactors actual inv U IntegerTable.unit
  dsimp only
  split_ifs <;> first | rfl | omega

theorem bin_actual (i : ℤ) : IntegerTable.bin (actual A) i = bin A i := by
  unfold IntegerTable.bin bin
  simp only [weight_actual]
  rfl

theorem valid_actual : IntegerTable.Valid (actual A) ↔ 0 < total A := by
  unfold IntegerTable.Valid total bins
  change 0 < ∑ i ∈ Finset.Icc ((half A : ℤ)-half A) ((half A : ℤ)+half A),
    IntegerTable.bin (actual A) i ↔ _
  simp only [sub_self,← two_mul,bin_actual]

variable (h : IntegerTable.Valid (actual A))
private abbrev wts (h : IntegerTable.Valid (actual A)) :=
  (IntegerTable.table (actual A) h).bins.weights

include h in
theorem cumulative_actual (z : ℤ) : (wts A h).cumulative z = cumulative A z := by
  change (∑ i ∈ Finset.Icc ((half A : ℤ)-half A) ((half A : ℤ)+half A),
    if i < z then IntegerTable.bin (actual A) i else 0) = _
  simp only [sub_self,← two_mul,bin_actual,cumulative,bins]

include h in
theorem search_actual (r n : ℕ) (l u : ℤ) :
    (wts A h).search r n l u = search A r n l u := by
  induction n generalizing l u with
  | zero => rfl
  | succ n ih =>
    rw [AdvancedEncryption.ExpLUT.Practical.CDT.Weights.search, search]
    simp only [cumulative_actual,ih]

include h in
theorem find_actual (u : Fin (2^64)) : (wts A h).findBin 64 u = findBin A u.val := by
  have e : (wts A h).total = total A := by
    change (∑ i ∈ Finset.Icc ((half A : ℤ)-half A) ((half A : ℤ)+half A),
      IntegerTable.bin (actual A) i) = _
    simp only [sub_self,← two_mul,bin_actual,total,bins]
  change (wts A h).search (u.val * (wts A h).total / 2^64) (2*half A+1)
    ((half A : ℤ)-half A) (half A + (half A : ℤ)+1) = _
  rw [search_actual,e,sub_self,← two_mul]
  rfl

theorem msb_actual (n x : ℕ) : msb n x = msbBits n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [msb,msbBits,ih]

theorem triple_actual : FiniteSampler.triple.enc = triple := by
  funext v
  simp only [triple,msb_actual]
  rfl

include h in
theorem one_actual (c : List Bool) :
    (FiniteSampler.one (IntegerTable.table (actual A) h)).read c = one A c := by
  unfold FiniteSampler.one one
  simp only [Function.comp_apply,triple_actual]
  let u := Function.invFun triple c
  let d := fun i : ℤ => i/2 * ((2^shift A : ℕ) : ℤ) + ((u.2.1.val % 2^shift A : ℕ) : ℤ)
  let z := fun i : ℤ => if i%2 = 0 then base A - d i else base A + 1 + d i
  let i := (wts A h).findBin 64 u.1
  change (if shift A = 0 ∨ IntegerTable.bin (actual A) i * u.2.2.val / U <
    IntegerTable.weight (actual A) (z i) then some (z i) else none) = _
  unfold i
  rw [find_actual,bin_actual,weight_actual]
  rfl

include h in
theorem retries_actual (n : ℕ) (c : List Bool) :
    (FiniteSampler.retries (IntegerTable.table (actual A) h) n).read c = retries A n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [FiniteSampler.retries, retries]
    simp only [FiniteSampler.Draw.thenRead,one_actual,ih]
    rfl

theorem gaussian_actual (c : List Bool) (i : ℕ) :
    FinitePE.gaussian (actual A) c i = gaussian A c i := by
  unfold FinitePE.gaussian gaussian
  split
  · rename_i hv
    rw [ite_eq_left ((valid_actual A).mp hv)]
    exact retries_actual A hv 128 _
  · rename_i hv
    rw [ite_eq_right (mt (valid_actual A).mpr hv)]

end
end ExpLUTSaved.CDT
