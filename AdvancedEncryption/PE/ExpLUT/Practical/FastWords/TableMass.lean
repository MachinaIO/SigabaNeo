import PE.ExpLUT.Practical.FastWords.Mass
import PE.ExpLUT.Practical.FastWords.Table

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
open scoped Classical
variable {A : Parameters} {x s : Q}

def candidate (x : Q) (r : Bool) (o : ℕ) :=
  if r then floorWord x + 1 + o else floorWord x - o

theorem residual {z : ℤ} (h : Good x z) (r : Bool) (o : ℕ) :
    (candidate x r o * unit - z).natAbs = gap z r + o*R := by
  rw [candidate,floor_word h,gap,residue]
  unfold R unit FixedPoint.Limbs.radix
  cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem mass_exact {t : Q} (h : NatRep t n) (f : Factors) :
    (mass t f).val = if n ≥ 10*R then 0 else
      (List.finRange 70).foldl (fun y i =>
        if (n*n/R/2).testBit i.val then y * (f i).val / unit else y) (unit-1) := by
  rw [mass]
  have clean := Good.clean h
  by_cases e : 10*R ≤ n
  · rw [ite_eq_left e,ite_eq_left (Or.inr (by rw [h.high];exact (Nat.le_div_iff_mul_le (by decide)).mpr e))]
    rfl
  have hh : ¬(t.bad ∨ 10 ≤ t.mag.hi.val) := by
    rw [h.high,Nat.le_div_iff_mul_le (by decide)]
    exact not_or.mpr ⟨clean,e⟩
  rw [ite_eq_right hh,ite_eq_right e,mass_fold,(square_half h (lt_of_not_ge e)).val]
  rfl

theorem SafeTable.mass_ok (h : SafeTable x s A) (r : Bool) {o : ℕ} (ho : o < 2^60) :
    (mass (distance x s r o) A.factors).val = weight A (candidate x r o) := by
  rw [mass_exact (h.distance_ok r ho),IntegerTable.weight]
  simp only [residual h.center,ticks]
  rfl

theorem SafeTable.internal (h : SafeTable x s A) (r : Bool) {o : ℕ} (ho : o < 2^60) :
    let t := distance x s r o
    ¬t.bad ∧ (t.mag.hi.val < 10 → ¬(squareHalf t).bad) := by
  have ht := h.distance_ok r ho
  refine ⟨Good.clean ht,fun e => Good.clean (square_half ht ?_)⟩
  rw [← Nat.div_lt_iff_lt_mul (by decide : 0 < R),← ht.high]
  exact e

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
