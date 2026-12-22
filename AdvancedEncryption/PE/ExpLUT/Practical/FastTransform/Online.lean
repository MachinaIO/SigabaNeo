import PE.ExpLUT.Practical.FastTransform.Seed
import PE.ExpLUT.Practical.FastTransform.Energy

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

variable {s γ K L U e t h g b δ : ℝ}

def endLoss (p : Params) (d : ℕ) := 2*LDL.ulp 64 + lastLoss d / p.n

theorem final_round (a : Plan p d e) (hf : bits P = 64) (z : Seed p → ℤ) (i : Coordinate p) :
    |dec d I P z i - inverse (ps P d) (applyQ d I P (seedQ d P (residues P z))) i| ≤ endLoss p d := by
  rw [dec,centersQ,hf,center_decode]
  let x := applyQ d I P (seedQ d P (residues P z)) i.1
  have he : inverse (ps P d) (applyQ d I P (seedQ d P (residues P z))) i =
      (adj (p := p) (S p d) x i.2 / (p.n:ℂ)).re := by
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_re]
    rfl
  rw [he,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (inverse_round a x i.2)

def initErr (d : ℕ) (P : Profile p) (z : Seed p → ℤ) :=
  seedQ d P (residues P z) - forward (pf P d) (input z)

theorem init_round (a : Plan p d e) (hg : P.grid = 48) (hc : P.seedCut = radius)
    {z : Seed p → ℤ} (hz : z ∈ good (Seed p)) (i : SpectralSampler.Row p) (j : Fin p.n) :
    ‖seedQ d P (residues P z) i j - forward (pf P d) (input z) i j‖ ≤ forwardLoss d := by
  simp only [seedQ,decoded_input P hg hc hz]
  exact embed_round a (fun l => input z (index i l)) j

theorem round_blockQ (d : ℕ) (I : Input p) (P : Profile p) (hf : bits P = 64) (w : Spectrum p) (a : SpectralSampler.Row p) (j : Fin p.n) :
    ‖applyQ d I P w a j - blockMap d I P (w) a j‖ ≤ blockCap P := by
  have hp : ∀ (n : ℕ) (v x : CV n), ‖(∑ i, LDL.times 64 (v i) (x i)) - ∑ i, v i*x i‖ ≤ n*(4*LDL.ulp 64) :=
    fun _ v x => by simpa only [hf] using raw_products P v x
  cases a with
  | inr k =>
    refine (round_err _ _).trans ?_
    unfold blockCap
    rw [hf]
    unfold LDL.ulp
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  | inl i =>
    simp only [applyQ,blockMap,LinearMap.coe_mk,AddHom.coe_mk,blockCap,hf,add_sub_add_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_
      (hp _ (lowerQ d I P j i) (fun k => w (.inl k) j)))
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (round_err _ _) ?_)
    rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hp _ (fun k => slots d I.T j k i)
      (fun k => w (.inr k) j)) (abs_nonneg _)

def displacement (d : ℕ) (I : Input p) (P : Profile p) (z : Seed p → ℤ) :=
  let v := dec d I P z - perUnit (linearMapQ d I P) *ᵥ realVec z
  v ⬝ᵥ v

def fixedCost (d : ℕ) (P : Profile p) :=
  1001*((p.mB*p.n:ℕ):ℝ)*(endLoss p d)^2 +
    1.001*1.004*1001*(p.mB*blockCap P^2)
theorem both_stagesQ (c : Scalars P s γ K L) (r : Cert d I s)
    (hb : pre P + localCost s K L ≤ b) (hpos : 0 < b)
    (z : Seed p → ℤ) :
    es (applyQ d I P (seedQ d P (residues P z)) - blockMap d I P (forward (pf P d) (input z))) ≤
      1.001*b*es (initErr d P z) + 1001*(p.n*(p.mB*blockCap P^2)) := by
  let v := applyQ d I P (seedQ d P (residues P z))
  let q := blockMap d I P (seedQ d P (residues P z))
  let w := blockMap d I P (forward (pf P d) (input z))
  have h₁ : es (q-w) ≤ b*es (initErr d P z) := by
    unfold q w
    rw [← map_sub]
    exact forward_energyQ c r hb hpos _
  have h₂ : es (v-q) ≤ p.n*(p.mB*blockCap P^2) :=
    es_bound (round_blockQ d I P c.f (seedQ d P (residues P z)))
  have h₃ : es (v-w) ≤ 1.001*es (q-w) + 1001*es (v-q) := by
    conv_lhs => rw [show v-w = q-w+(v-q) by abel]
    unfold es
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      change energy ((q-w) i+(v-q) i) ≤ _
      simpa only [show 1+(0.001:ℝ)=1.001 by norm_num,show 1+(0.001:ℝ)⁻¹=1001 by norm_num]
        using en_split ((q-w) i) ((v-q) i) 0.001 (by norm_num)
  exact h₃.trans (by linarith only [h₁,h₂])

theorem point_boundQ (c : Scalars P s γ K L) (r : Cert d I s)
    (hupper : pre P + localCost s K L ≤ b) (hpos : 0 < b)
    (a₀ : Plan p d e) (ht : Table (ps P d) d (fe d e)) (hs : p.n*fe d e^2 ≤ t^2)
    (hp : 0 < t) (hu : t ≤ 1/1000) (z : Seed p → ℤ) :
    p.n * displacement d I P z ≤ p.n * fixedCost d P + linearLoss b * es (initErr d P z) := by
  let v := applyQ d I P (seedQ d P (residues P z))
  let w := blockMap d I P (forward (pf P d) (input z))
  let a := dec d I P z - inverse (ps P d) v
  let y := inverse (ps P d) (v-w)
  have h : dec d I P z - perUnit (linearMapQ d I P) *ᵥ realVec z = a+y := by
    rw [perUnit_applyQ]; unfold a y; rw [map_sub,sub_add_sub_cancel]
    rfl
  have ha : a ⬝ᵥ a ≤ ((p.mB*p.n:ℕ):ℝ)*(endLoss p d)^2 := by
    have hl (i : Coordinate p) : a i * a i ≤ (endLoss p d)^2 := by
      rw [← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (final_round a₀ c.f z i) 2
    simpa [dotProduct,Coordinate,Params.mB] using Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  have he := (inverse_all ht hs hp hu (v-w)).trans
    (mul_le_mul_of_nonneg_left (both_stagesQ c r hupper hpos z) (by norm_num : (0:ℝ) ≤ 1.004))
  change p.n * (y ⬝ᵥ y) ≤ _ at he
  unfold displacement fixedCost linearLoss
  dsimp only
  rw [h]
  have hn := dot_nonneg ((1000:ℝ) • a - y)
  simp only [add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul] at hn ⊢
  linarith only [he,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) p.n),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) p.n) hn]

theorem joint_onlineQ {W : ℝ} {u : Accuracy} (c : Scalars P s γ K L) (r : Cert d I s)
    (hupper : pre P + localCost s K L ≤ b) (hpos : 0 < b)
    (a₀ : Plan p d e) (ht : Table (ps P d) d (fe d e)) (hs : p.n*fe d e^2 ≤ t^2)
    (hp : 0 < t) (hu : t ≤ 1/1000) (hW : ∀ z ∈ good (Seed p), es (initErr d P z) ≤ p.n*(p.mB*W^2))
    (hm : 1001*((p.mB*p.n:ℕ):ℝ)*(endLoss p d)^2 +
      1.001*(1.004*(1.001*b*(p.mB*W^2)+1001*(p.mB*blockCap P^2))) ≤ 2*u.c^2) :
    Error d u I P (perUnit (linearMapQ d I P)) := by
  intro z hz
  have hn : 0 < (p.n:ℝ) := by rw [ht.size]; positivity
  apply (mul_le_mul_iff_right₀ hn).mp
  refine (point_boundQ c r hupper hpos a₀ ht hs hp hu z).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hm hn.le))
  have he := hW z hz
  unfold fixedCost linearLoss
  linarith only [mul_le_mul_of_nonneg_left he hpos.le]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
