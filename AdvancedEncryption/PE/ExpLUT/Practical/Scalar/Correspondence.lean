import PE.ExpLUT.Practical.Scalar.Rows
import PE.ExpLUT.Practical.Comparison

/-! Reindex the integer CDT exactly. The last, empty bin stays in the support.
The threshold, rejection count and capped masses include the abort outcome. -/
namespace AdvancedEncryption.ExpLUT.Practical.ConcreteTV.Scalar
open BlockSampler BlockSampler.IntegerTable CDT.Block FinitePE ScalarCertificate
open scoped ENNReal
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

/-- Numerical certificate row determined by the table standard deviation. -/
abbrev row (A : Parameters) := DyadicProfiles.table A.sigma

/-- The actual configuration returned by the project table constructor. -/
abbrev cfg (A : Parameters) (h : Valid A) := (table A h).bins

/-- The literal project vector indexes the certified exponents in increasing bit order. -/
theorem factor_eq : ∀ i : Fin 70, (factors i).val = FactorWords.factor i.val := by
  decide +kernel

variable (A : Parameters) (hf : A.factors = factors) (h : Valid A)

include hf in
theorem weight_eq (z : ℤ) : weight A z = ScaleBounds.word (row A) A.center z := by
  have idx : List.range 70 = (List.finRange 70).map Fin.val := by decide +kernel
  simp only [weight, hf, factor_eq, ScaleBounds.word, WordMass.mass, WordMass.bits,
    idx, List.foldl_map]
  rfl

theorem point_eq (i d : ℕ) :
    point (cfg A h) i d = FiniteBins.point (row A) A.center (i,d) := by
  have parity : ((i:ℤ) % 2 = 0) ↔ i % 2 = 0 := by omega
  change (if (i:ℤ) % 2 = 0 then A.center / unit - ((i:ℤ) / 2 * ↑(2^shift A : ℕ) + d)
    else A.center / unit + 1 + ((i:ℤ) / 2 * ↑(2^shift A : ℕ) + d)) =
      if i % 2 = 0 then A.center / unit - ↑(i / 2 * 2^shift A + d)
      else A.center / unit + 1 + ↑(i / 2 * 2^shift A + d)
  simp only [parity, Nat.cast_add, Nat.cast_mul, Int.natCast_div, Nat.cast_ofNat]

include hf in
private theorem bin_eq (i : ℕ) : (cfg A h).weights.w i = FiniteBins.bin (row A) A.center i := by
  have e : ((i:ℤ) = 2 * (half A : ℤ)) ↔ i = FiniteBins.count (row A) := by
    change _ ↔ i = 2 * half A
    omega
  change bin A i = _
  rw [FiniteBins.bin, ← point_eq A h, ← weight_eq A hf]
  simp only [bin, e, point, cfg, table, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, add_zero]

include hf in
private theorem cumulative_eq (i : ℕ) (hi : i ≤ 2 * half A + 1) :
    (cfg A h).weights.cumulative i = FiniteBins.cumul (row A) A.center i := by
  induction i with
  | zero =>
    rw [show FiniteBins.cumul (row A) A.center 0 = 0 from rfl]
    apply Finset.sum_eq_zero
    intro z hz
    have hz' := (Finset.mem_Icc.mp hz).1
    exact ite_eq_right (by omega)
  | succ i ih =>
    rw [Nat.cast_succ, CDT.Weights.cumulative_succ, ih (by omega), bin_eq A hf h]
    · simp [FiniteBins.cumul, List.range_succ]
    · change (i:ℤ) ∈ Finset.Icc ((half A:ℤ) - half A) ((half A:ℤ) + half A)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

include hf in
private theorem total_eq : (cfg A h).weights.total = FiniteBins.total (row A) A.center := by
  change _ = FiniteBins.cumul (row A) A.center (2 * half A + 1)
  rw [← cumulative_eq A hf h _ le_rfl]
  apply Finset.sum_congr rfl
  intro z hz
  have hz' := (Finset.mem_Icc.mp hz).2
  change z ≤ (half A:ℤ) + half A at hz'
  exact (ite_eq_left (show z < ((2 * half A + 1 : ℕ) : ℤ) by omega)).symm

include hf in
private theorem cut_eq (i : ℕ) (hi : i ≤ 2 * half A + 1) :
    cut (cfg A h) 64 i = BlockCounts.cut (row A) A.center i := by
  rw [cut, cumulative_eq A hf h i hi, total_eq A hf h]
  rfl

include hf in
private theorem threshold_eq (i d : ℕ) :
    threshold (cfg A h) 64 i d = BlockCounts.threshold (row A) A.center (i,d) := by
  have e : (cfg A h).shift = 0 ↔ (row A).step = 1 := by
    change shift A = 0 ↔ 2 ^ shift A = (1:ℕ)
    simp
  have hw : (cfg A h).mass = weight A := rfl
  simp only [threshold, hw, bin_eq A hf h, point_eq A h, weight_eq A hf, e, BlockCounts.threshold]
  rfl

/-- The full support, even at the trailing bin where the rank is zero. -/
theorem positions_eq : positions (cfg A h) = FiniteBins.positions (row A) A.center := by
  ext z
  simp only [positions, FiniteBins.positions, FiniteBins.allPairs, Finset.mem_image,
    Finset.mem_product, Finset.mem_range, bins, Finset.mem_Icc, Prod.exists]
  change (∃ i : ℤ, ∃ d : ℕ, (((half A:ℤ) - half A ≤ i ∧ i ≤ (half A:ℤ) + half A) ∧
    d < 2^shift A) ∧ point (cfg A h) i d = z) ↔
    ∃ i d : ℕ, (i < 2 * half A + 1 ∧ d < 2^shift A) ∧ FiniteBins.point (row A) A.center (i,d) = z
  constructor
  · rintro ⟨i,d,⟨⟨hl,hu⟩,hd⟩,he⟩
    refine ⟨i.toNat,d,⟨by omega,hd⟩,?_⟩
    rwa [← point_eq A h, Int.toNat_of_nonneg (by omega : 0 ≤ i)]
  · rintro ⟨i,d,⟨hi,hd⟩,he⟩
    exact ⟨i,d,⟨⟨by omega, by omega⟩,hd⟩,(point_eq A h i d).trans he⟩

include hf in
theorem triples_eq (hs : shift A ≤ 64) (z : Option ℤ) :
    triples (cfg A h) 64 z = BlockCounts.triples (row A) A.center z := by
  have offset : 2^(64 - (cfg A h).shift) = DyadicRows.U / (row A).step := by
    change (2:ℕ)^(64-shift A) = 2^64 / 2^shift A
    have he : (2:ℕ)^64 = 2^(64-shift A)*2^shift A := by rw [← pow_add, Nat.sub_add_cancel hs]
    rw [he, Nat.mul_div_cancel _ (by positivity)]
  rw [triples, BlockCounts.triples, FiniteBins.allPairs, Finset.sum_product]
  symm
  refine Finset.sum_bij (fun i _ => (i:ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    have hb : i < 2 * half A + 1 := Finset.mem_range.mp hi
    change (i:ℤ) ∈ Finset.Icc ((half A:ℤ) - half A) ((half A:ℤ) + half A)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ he
    exact Int.ofNat_injective he
  · intro i hi
    change i ∈ Finset.Icc ((half A:ℤ) - half A) ((half A:ℤ) + half A) at hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact ⟨i.toNat, Finset.mem_range.mpr (show i.toNat < 2 * half A + 1 by omega), by omega⟩
  · intro i hi
    have hb : i < 2 * half A + 1 := Finset.mem_range.mp hi
    rw [← Nat.cast_succ, cut_eq A hf h _ hb, cut_eq A hf h i hb.le, offset,
      Fin.sum_univ_eq_sum_range (CDT.Block.multiplicity (cfg A h) 64 z i), Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    cases z <;> simp only [CDT.Block.multiplicity, threshold_eq A hf h, point_eq A h] <;> rfl

include hf in
theorem atom_eq (hs : shift A ≤ 64) (z : Option ℤ) :
    atom (cfg A h) 64 z = ENNReal.ofReal (BlockCounts.atom (row A) A.center z) := by
  rw [atom, triples_eq A hf h hs, BlockCounts.atom, PointBounds.u,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
  simp only [Nat.cast_pow, Nat.cast_ofNat, ENNReal.ofReal_pow (show (0:ℝ) ≤ 2^64 by positivity),
    ENNReal.ofReal_pow (show (0:ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]

include hf in
theorem capped_eq (hs : shift A ≤ 64) (z : Option ℤ) :
    capped (cfg A h) 64 128 z = CappedLaw.capped (BlockCounts.X (row A) A.center)
      (BlockCounts.atom (row A) A.center none) z := by
  cases z <;> simp only [capped, CappedLaw.capped, BlockCounts.X, atom_eq A hf h hs]

include hf in
theorem gaussianUpper_eq (hs : shift A ≤ 64) (s : ℝ) :
    gaussianUpper (table A h) s A.center 64 = DyadicProfiles.upper A.sigma s A.center := by
  unfold gaussianUpper
  rw [positions_eq A h]
  apply Finset.sum_congr rfl
  intro z _
  rw [capped_eq A hf h hs]
  cases z <;> rfl

end
end AdvancedEncryption.ExpLUT.Practical.ConcreteTV.Scalar
