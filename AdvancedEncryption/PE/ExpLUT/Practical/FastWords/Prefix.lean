import PE.ExpLUT.Practical.FastWords.Calls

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
open BlockSampler BlockSampler.IntegerTable
variable {w : Inputs} {a b t : ℤ} {x : Q}
variable {v : Compact.R p} {i : Tower p} {j : Place p} {r : Fin p.n} {D : Draws p}

theorem lift_error {g : Geometry P} (hj : j.val = 0)
    (ht : Drew g v (i,r,j) D t) :
    |t*(p.qPrimes.get i:ℤ) - (-canonical v i r)| ≤ 98*(p.qPrimes.get i:ℤ) :=
  ConcreteRange.generated_error P _ g.initialized v (i,r,j) D
    (by exact_mod_cast (g.primes i).1)
    (by simp [GPV.center,hj,canonical,unit]) (g.widths _).2 ht

theorem digit_error {g : Geometry P} (hj : j.val ≠ 0)
    (ht : Drew g v (i,r,j) D a) :
    |a*(GPV.normSq p j.val:ℤ) - rest v D i r*(p.betaG:ℤ)^j.val| ≤
      98*(GPV.normSq p j.val:ℤ) :=
  ConcreteRange.generated_error P _ g.initialized v (i,r,j) D
    (by exact_mod_cast (g.norm _ j.isLt).1)
    (by simp [GPV.center,hj,rest,unit]) (g.widths _).2 ht

theorem lift_ok {g : Geometry P} (hj : j.val = 0) (h : Start D i r)
    (ht : Drew g v (i,r,j) D t) :
    let y := rest v (GPV.write (i,r,j) D t) i r
    |t| ≤ 99 ∧ |y| < 2^37 ∧ Whole (startWord v i r t) y := by
  dsimp only
  rw [rest_lift h hj]
  have hp := g.primes i
  have hv := canonical_range g v i r
  have he := lift_error hj ht
  rw [abs_le] at he
  have hs : |t| ≤ 99 := by
    have hq : 0 < (p.qPrimes.get i : ℤ) := by omega
    apply Int.le_of_mul_le_mul_right _ hq
    rw [← abs_of_pos hq,← abs_mul,abs_of_pos hq,abs_le]
    omega
  have hh : |canonical v i r+t*(p.qPrimes.get i:ℤ)| < 2^37 := by rw [abs_lt];omega
  exact ⟨hs,hh,(whole_int (by rw [abs_lt];omega)).plus
    ((whole_int (by omega)).times (whole_int (by rw [abs_lt];omega)) (by rw [abs_lt];omega))
    (by omega)⟩

theorem update_ok (g : Geometry P) (hj : j.val ≠ 0) (h : D.a i j r = 0)
    (hx : Whole x (rest v D i r)) (ha : |a| ≤ 2^20)
    (hb : |rest v D i r - a * (p.betaG:ℤ)^j.val| < 2^64) :
    Whole (updateWord x j a) (rest v (GPV.write (i,r,j) D a) i r) := by
  have hp := (digit_power g j.isLt).whole
  rw [Nat.cast_pow] at hp
  have hr : |(p.betaG:ℤ)^j.val| ≤ 2^20 := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast g.power _ j.isLt
  rw [rest_digit hj h]
  refine hx.minus ((whole_int (by omega)).times hp ?_) hb
  rw [abs_mul]
  exact (mul_le_mul ha hr (abs_nonneg _) (by positivity)).trans_lt (by norm_num)

def Returned (x : Q) (v : Compact.R p) (i : Tower p) (r : Fin p.n) (zero : Place p) (D : Draws p) :=
  ¬x.bad ∧ x.mag.hi.val < 2^63 ∧ lastWord x = finishDigit v D i zero r ∧
    ∀ j, |finishDigit v D i j r| ≤ 2^20

theorem other_digit {l : Place p} (hj : j.val ≠ 0) (hne : l ≠ j) :
    (GPV.write (i,r,j) D a).a i l r = D.a i l r := by
  simp [GPV.write,hj,hne]

theorem same_digit (hj : j.val ≠ 0) :
    (GPV.write (i,r,j) D a).a i j r = a := by simp [GPV.write,hj]

theorem initial_digit (hj : j.val = 0) (h : Start D i r) (l : Place p) :
    (GPV.write (i,r,j) D t).a i l r = 0 := by
  unfold Start at h
  simp [GPV.write,hj,h]

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
