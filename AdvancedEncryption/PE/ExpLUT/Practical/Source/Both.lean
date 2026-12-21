import PE.ExpLUT.Practical.Source.White

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {P : Profile p} {I : Input p} {s γ K L U e t h g b δ : ℝ} {d : ℕ}

def powerCost (P : Profile p) (b : ℝ) :=
  1.001*b*(p.mB*whiteCap P^2)+1001*(p.mB*blockCap P^2)

def whiteErr (P : Profile p) (z : Seed p → ℤ) :=
  white P (residues P z) - forward P (input z)


def displacementSq (I : Input p) (P : Profile p) (z : Seed p → ℤ) :=
  let v := decoded I P z - perUnit (matrix I P) *ᵥ realVec z
  v ⬝ᵥ v

def fixedLoss (P : Profile p) :=
  1001*((p.mB*p.n:ℕ):ℝ)*(5*LDL.ulp (bits P))^2 +
    1.001*1.004*1001*(p.mB*blockCap P^2)
def linearLoss (b : ℝ) := 1.001*1.004*1.001*b

theorem both_stages (c : Scalars P s γ K L) (r : Check P I.T s U)
    (hb : pre P + localCost s K L ≤ b) (hpos : 0 < b)
    (z : Seed p → ℤ) :
    es (transformed I P (residues P z) - blocks I P (forward P (input z))) ≤
      1.001*b*es (whiteErr P z) + 1001*(p.n*(p.mB*blockCap P^2)) := by
  let v := transformed I P (residues P z)
  let q := blocks I P (white P (residues P z))
  let w := blocks I P (forward P (input z))
  have h₁ : es (q-w) ≤ b*es (whiteErr P z) := by
    unfold q w
    rw [← map_sub]
    exact forward_energy c r hb hpos _
  have h₂ : es (v-q) ≤ p.n*(p.mB*blockCap P^2) :=
    es_bound (round_block I P (residues P z))
  have h₃ : es (v-w) ≤ 1.001*es (q-w) + 1001*es (v-q) := by
    conv_lhs => rw [show v-w = q-w+(v-q) by abel]
    unfold es
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      change energy ((q-w) i+(v-q) i) ≤ _
      simpa only [show 1+(0.001:ℝ)=1.001 by norm_num,show 1+(0.001:ℝ)⁻¹=1001 by norm_num]
        using en_split ((q-w) i) ((v-q) i) 0.001 (by norm_num)
  exact h₃.trans (by linarith only [h₁,h₂])

theorem point_bound (c : Scalars P s γ K L) (r : Check P I.T s U)
    (hupper : pre P + localCost s K L ≤ b) (hpos : 0 < b)
    (ht : Table P d e) (hs : p.n*e^2 ≤ t^2)
    (hp : 0 < t) (hu : t ≤ 1/1000) (z : Seed p → ℤ) :
    p.n * displacementSq I P z ≤ p.n * fixedLoss P + linearLoss b * es (whiteErr P z) := by
  let v := transformed I P (residues P z)
  let w := blocks I P (forward P (input z))
  let a := decoded I P z - inverse P v
  let y := inverse P (v-w)
  have h : decoded I P z - perUnit (matrix I P) *ᵥ realVec z = a+y := by
    rw [perUnit_apply]; unfold a y; rw [map_sub,sub_add_sub_cancel]
    rfl
  have ha : a ⬝ᵥ a ≤ ((p.mB*p.n:ℕ):ℝ)*(5*LDL.ulp (bits P))^2 := by
    have hl (i : Coordinate p) : a i * a i ≤ (5*LDL.ulp (bits P))^2 := by
      rw [← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (last_round I P z i) 2
    simpa [dotProduct,Coordinate,Params.mB] using Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  have he := (inverse_all ht hs hp hu (v-w)).trans
    (mul_le_mul_of_nonneg_left (both_stages c r hupper hpos z) (by norm_num : (0:ℝ) ≤ 1.004))
  change p.n * (y ⬝ᵥ y) ≤ _ at he
  unfold displacementSq fixedLoss linearLoss
  dsimp only
  rw [h]
  have hn := dot_nonneg ((1000:ℝ) • a - y)
  simp only [add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul] at hn ⊢
  linarith only [he,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) p.n),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) p.n) hn]
theorem joint_online {u : Accuracy} (c : Scalars P s γ K L) (r : Check P I.T s U)
    (hupper : pre P + localCost s K L ≤ b) (hpos : 0 < b)
    (ht : Table P d e) (hs : p.n*e^2 ≤ t^2)
    (hp : 0 < t) (hu : t ≤ 1/1000) (hg : P.grid = 48) (hc : P.seedCut = radius)
    (hm : 1001*((p.mB*p.n:ℕ):ℝ)*(5*LDL.ulp (bits P))^2 +
      1.001*(1.004*powerCost P b) ≤ 2*u.c^2) :
    ErrorBound u I P (perUnit (matrix I P)) := by
  intro z hz
  have hn : 0 < (p.n:ℝ) := by rw [ht.size]; positivity
  apply (mul_le_mul_iff_right₀ hn).mp
  refine (point_bound c r hupper hpos ht hs hp hu z).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hm hn.le))
  have he : es (whiteErr P z) ≤ p.n*(p.mB*whiteCap P^2) :=
    es_bound (round_white P hg hc hz)
  unfold fixedLoss linearLoss powerCost
  linarith only [mul_le_mul_of_nonneg_left he hpos.le]

end
end AdvancedEncryption.ExpLUT.Practical.Source
