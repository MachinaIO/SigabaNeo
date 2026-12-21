import PE.ExpLUT.Practical.FastTransformChecks

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

open FixedPoint.Limbs
open scoped Classical

abbrev Mag := FixedPoint.Limbs.Pair
abbrev U := FixedPoint.Limbs.Word
abbrev R := FixedPoint.Limbs.radix
abbrev limit := R^2

def limb (n : ℕ) : U := ⟨n%R,Nat.mod_lt _ (by decide)⟩
def splitMag (n : ℕ) : Mag := ⟨limb n,limb (n/R)⟩

theorem val_split (n : ℕ) : (splitMag n).val = n%limit := by
  change n%R + R*(n/R%R) = _
  unfold limit R FixedPoint.Limbs.radix
  omega

theorem split_exact {n : ℕ} (h : n < limit) : (splitMag n).val = n := by
  rw [val_split,Nat.mod_eq_of_lt h]

theorem top_bit (a : Mag) : a.hi.val >>> 63 = a.val / 2^127 := by
  have := a.lo.isLt
  rw [Nat.shiftRight_eq_div_pow]
  unfold FixedPoint.Limbs.Pair.val
  unfold FixedPoint.Limbs.radix at *
  omega

def shiftIn (a : Mag) (b : ℕ) : Mag :=
  ⟨limb ((a.lo.val <<< 1) ||| b),limb ((a.hi.val <<< 1) ||| (a.lo.val >>> 63))⟩

theorem shifted_value (a : Mag) {b : ℕ} (hb : b < 2) :
    (shiftIn a b).val + limit * (a.hi.val >>> 63) = 2*a.val+b := by
  have hl := a.lo.isLt
  have hh := a.hi.isLt
  have he : a.lo.val >>> 63 < 2^1 := by
    rw [Nat.shiftRight_eq_div_pow]
    unfold FixedPoint.Limbs.radix at hl
    omega
  simp only [shiftIn,FixedPoint.Limbs.Pair.val,limb,← Nat.shiftLeft_add_eq_or_of_lt he,
    ← Nat.shiftLeft_add_eq_or_of_lt (show b < 2^1 from hb)]
  simp only [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  unfold limit R FixedPoint.Limbs.radix at *
  omega

def test (t a : Mag) :=
  ¬ (middle t t).2 ∧ (less (middle t t).1 a ∨
    (¬ less a (middle t t).1 ∧ (wide t.lo t.lo).lo.val = 0))

/-- Set a candidate bit in the two-limb magnitude. -/
def trial (t : Mag) (k : ℕ) : Mag := splitMag (t.val ||| 2^k)

def sqrtLoop (a : Mag) : ℕ → Mag → Mag
  | 0, t => t
  | k+1, t =>
    let u := trial t k
    sqrtLoop a k (if test u a then u else t)

theorem sqrt_loop (a : Mag) (k : ℕ) (t : Mag) (h : t.val+2^k ≤ limit)
    (hd : 2^k ∣ t.val) : (sqrtLoop a k t).val = search (a.val*R) k t.val := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have htrial : (trial t k).val = t.val + 2^k := by
      obtain ⟨j,hj⟩ := hd
      rw [trial,val_split,hj,← Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k))]
      apply Nat.mod_eq_of_lt
      rw [← hj]
      exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)) _) h
    have ht : test (trial t k) a ↔ (t.val+2^k)^2 ≤ a.val*R := by
      rw [test,square_test,htrial]
    have h' := dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) hd
    rw [pow_succ] at h
    rw [sqrtLoop,search]
    simp only [ht]
    split
    · rw [ih _ (by rw [htrial];omega) (by rw [htrial];exact dvd_add h' dvd_rfl),htrial]
    · exact ih _ (by omega) h'

def zeroPair : Mag := ⟨0,0⟩
def rootMag (a : Mag) := sqrtLoop a 96 zeroPair

theorem rootMag_spec (a : Mag) : (rootMag a).val = sqrtRaw 64 a.val := by
  rw [rootMag,sqrt_loop _ _ _ (by decide) (by change _ ∣ 0;exact dvd_zero _)]
  exact search_scaled _

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
