import PE.ExpLUT.Practical.Strict.Mix

namespace AdvancedEncryption.ExpLUT.Practical.Source.Strict
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m d : ℕ}
variable {s γ K L U e t h g b δ : ℝ}

open Finset

theorem combine (c : ℕ → ℂ) (hc : ∑ k ∈ range m, ‖c k‖ ≤ t)
    (v : ℕ → ι → ℂ) (hb : 0 ≤ b) (h : ∀ k, energy (v k) ≤ b) :
    energy (fun i => ∑ k ∈ range m, c k*v k i) ≤ t^2*b := by
  have ht : 0 ≤ t := le_trans (by positivity) hc
  have hx (i : ι) :
      ‖∑ k ∈ range m, c k*v k i‖^2 ≤ t * ∑ k ∈ range m, ‖c k‖ * ‖v k i‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul]
    have ha := sum_mul_sq_le_sq_mul_sq (range m)
      (fun k => Real.sqrt ‖c k‖) (fun k => Real.sqrt ‖c k‖ * ‖v k i‖)
    simp only [← mul_assoc,← sq,mul_pow,Real.sq_sqrt (norm_nonneg _)] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  refine (sum_le_sum (s := univ) fun i _ => hx i).trans ?_
  rw [← mul_sum,sum_comm]
  simp only [← mul_sum]
  rw [sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hb)
  rw [sum_mul]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)

theorem Mix.forward_bound (a : Mix P d t) (hn : p.n = 2*2^d) (x : Vec p) :
    energy (ft (p := p) P.roots x - ft (p := p) (idealRoots p d) x) ≤ t^2*(p.n*(x ⬝ᵥ x)) := by
  let v (k : ℕ) (j : Fin p.n) := ft (p := p) (idealRoots p d) x (a.perm k j)
  have he : ft (p := p) P.roots x - ft (p := p) (idealRoots p d) x =
      fun j => ∑ k ∈ range (2^d), a.c k*v k j := by
    funext j
    simp only [Pi.sub_apply,ft,← sum_sub_distrib,← sub_mul,a.err,sum_mul,mul_assoc,v,mul_sum]
    exact sum_comm
  rw [he]
  refine combine a.c a.cost v (mul_nonneg (Nat.cast_nonneg _) (dot_nonneg _)) fun k => ?_
  unfold energy v
  rw [Equiv.sum_comp (a.perm k) (fun j => ‖ft (p := p) (idealRoots p d) x j‖^2),plancherel_sq hn]

theorem Mix.rows (a : Mix P d t) (hn : p.n = 2*2^d) (y : Coordinate p → ℝ) :
    es (ftRows P.roots y - ftRows (idealRoots p d) y) ≤ t^2*(p.n*(y ⬝ᵥ y)) := by
  rw [dotProduct,Fintype.sum_prod_type,mul_sum,mul_sum]
  exact sum_le_sum fun j _ => a.forward_bound hn (fun i => y (j,i))

theorem Mix.adj_bound (a : Mix P d t) (hn : p.n = 2*2^d) (w : CV p.n) :
    energy (adj (p := p) P.roots w - adj (p := p) (idealRoots p d) w) ≤ t^2*(p.n*energy w) := by
  let v (k : ℕ) := adj (p := p) (idealRoots p d) (fun j => w ((a.perm k).symm j))
  have he : adj (p := p) P.roots w - adj (p := p) (idealRoots p d) w =
      fun i => ∑ k ∈ range (2^d), conj (a.c k)*v k i := by
    funext i
    simp only [Pi.sub_apply,adj,← sum_sub_distrib,← sub_mul,← map_sub,a.err,map_sum,
      map_mul,sum_mul,mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum]
    congr 1
    unfold v adj
    conv_rhs => rw [← Equiv.sum_comp (a.perm k)]
    simp
  rw [he]
  refine combine (m := 2^d) (fun k => conj (a.c k)) (by simpa only [Complex.norm_conj] using a.cost) v
    (mul_nonneg (Nat.cast_nonneg _) (en_pos _)) fun k => ?_
  unfold v
  rw [adj_exact hn]
  unfold energy
  rw [Equiv.sum_comp (a.perm k).symm (fun j => ‖w j‖^2)]

variable {T : Trap p}

theorem Mix.response (a : Mix P d t)
    (r : Check P T s U) (hr : Embedded P T d h) (sp : 0 < s) (hp : 0 < h)
    (j : Fin p.n) (x : CV p.mBar) :
    energy (resp (p := p) (rawBlock T P j) x - exactResponse T d x j) ≤
      t^2*((s+h)^2*energy x) := by
  let v (k : ℕ) := exactResponse T d x (a.perm k j)
  have he : resp (p := p) (rawBlock T P j) x - exactResponse T d x j =
      fun i => ∑ k ∈ range (2^d), conj (a.c k)*v k i := by
    funext i
    simp only [Pi.sub_apply,resp,rawBlock,exactResponse,exactBlock,ft,v]
    simp_rw [distribute]
    simp only [← sum_sub_distrib,← sub_mul,← map_sub,a.err,map_sum,map_mul,sum_mul,mul_assoc,mul_sum]
    exact sum_comm
  rw [he]
  refine combine (m := 2^d) (fun k => conj (a.c k)) (by simpa only [Complex.norm_conj] using a.cost) v
    (mul_nonneg (sq_nonneg _) (en_pos _)) fun k => ?_
  exact exact_bound r hr sp hp _ _

theorem Mix.improve {h' : ℝ} (hs : Mix P d t)
    (r : Check P T s U) (hr : Embedded P T d h) (sp : 0 < s) (hp : 0 < h)
    (hc : 1.001*(t^2*(s+h)^2)+1001*(p.tau*(p.mBar*(whiteLoss P)^2)) ≤ h'^2) :
    Embedded P T d h' := by
  intro j x
  let v := resp (p := p) (viewed P T j) x
  let q := resp (p := p) (rawBlock T P j) x
  let y := exactResponse T d x j
  have h₁ : energy (q-y) ≤ t^2*((s+h)^2*energy x) := hs.response r hr sp hp j x
  have h₂ : energy (v-q) ≤ p.tau*(p.mBar*(whiteLoss P)^2)*energy x := rounding_stage P j T x
  have h₃ := en_split (q-y) (v-q) 0.001 (by norm_num)
  rw [show q-y+(v-q) = v-y by abel] at h₃
  norm_num at h₃
  change energy (v-y) ≤ _
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hc (en_pos x)]

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict
