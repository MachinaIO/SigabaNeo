import PE.ExpLUT.Practical.FastTransform.Range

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

def seedRow (P : Profile p) (z : Seeds P) (i : SpectralSampler.Row p) (l : Fin p.n) :=
  decode P.grid (z (index i l)).valMinAbs

theorem white_input (hs : Surrogate P) (z : Seeds P) (i : SpectralSampler.Row p) (l : Fin p.n) :
    |seedRow P z i l| ≤ 24 := by
  let _ : NeZero (2*P.seedCut+1) := ⟨by omega⟩
  have hz := ZMod.natAbs_valMinAbs_le (z (index i l))
  have hb : |(z (index i l)).valMinAbs| ≤ (24:ℤ)*2^48 := by
    have hh : P.seedCut = 24*2^48 := hs.seed
    rw [Int.abs_eq_natAbs]
    omega
  rw [seedRow,decode,hs.whiteGrid,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^48),
    div_le_iff₀ (by positivity)]
  exact_mod_cast hb

theorem trap_input (T : Trap p) (h : rawEnergy T ≤ 116000^2)
    (a : Fin p.mBar) (k : Fin p.tau) (l : Fin p.n) : |trapRow T a k l| ≤ 116000 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,sq]
  have ha : trapRow T a k ⬝ᵥ trapRow T a k ≤ ∑ j, trapRow T j k ⬝ᵥ trapRow T j k :=
    Finset.single_le_sum (f := fun j => trapRow T j k ⬝ᵥ trapRow T j k)
      (fun j _ => dot_nonneg _) (Finset.mem_univ a)
  have hk : (∑ j, trapRow T j k ⬝ᵥ trapRow T j k) ≤ rawEnergy T :=
    Finset.single_le_sum (f := fun i => ∑ j, trapRow T j i ⬝ᵥ trapRow T j i)
      (fun _ _ => Finset.sum_nonneg fun _ _ => dot_nonneg _) (Finset.mem_univ k)
  exact (Finset.single_le_sum (f := fun i => trapRow T a k i * trapRow T a k i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ l)).trans (ha.trans (hk.trans h))

theorem white_range (a : Plan p d e) (hd : d ≤ 14) (hs : Surrogate P)
    (z : Seeds P) (i : SpectralSampler.Row p) :
    ForwardRange d (fun l => (seedRow P z i l:ℂ)) 800000 :=
  forward_range a hd _ (A := 24) (fun l => by
    rw [Complex.norm_real,Real.norm_eq_abs];exact white_input hs z i l) (by norm_num)
    (by norm_num [LDL.ulp])

theorem trap_range (a : Plan p d e) (hd : d ≤ 14) (T : Trap p) (h : rawEnergy T ≤ 116000^2)
    (i : Fin p.mBar) (k : Fin p.tau) :
    ForwardRange d (fun l => (trapRow T i k l:ℂ)) (4*10^9) :=
  forward_range a hd _ (A := 116000) (fun l => by
    rw [Complex.norm_real,Real.norm_eq_abs];exact trap_input T h i k l) (by norm_num)
    (by norm_num [LDL.ulp])

theorem white_energy (a : Plan p d e) (ht : Table (pf P d) d (fe d e))
    (he : p.n*fe d e^2 ≤ (1/1000:ℝ)^2) (hs : Surrogate P)
    (hn : (p.n:ℝ) ≤ 32768) (hr : forwardLoss d ≤ 1)
    (z : Seeds P) (i : SpectralSampler.Row p) : energy (seedQ d P z i) ≤ 3*10^12 := by
  let x := seedRow P z i
  let u := ft (p := p) (idealRoots p d) x
  let v := ft (p := p) (F p d) x
  let w := seedQ d P z i
  have hx : x ⬝ᵥ x ≤ 32768 * (24:ℝ)^2 := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun l _ =>
      pow_le_pow_left₀ (abs_nonneg _) (white_input hs z i l) 2
    simp only [sq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    exact (show x ⬝ᵥ x ≤ p.n * (24:ℝ)^2 by simpa only [dotProduct,sq] using hh).trans
      (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  have hu : energy u ≤ 32768*(32768*(24:ℝ)^2) :=
    (plancherel_sq a.size x).le.trans (mul_le_mul hn hx (dot_nonneg _) (by norm_num))
  have hv : energy (v-u) ≤ 32768*((1/1000:ℝ)^2*(32768*24^2)) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => ft_error ht he x j
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul hn (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (dot_nonneg _)) (by norm_num))
  have hw : energy (w-v) ≤ 32768 := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((embed_round a x j).trans hr) 2
    exact (show _ ≤ (p.n:ℝ) from hh.trans (by simp)).trans hn
  have h₁ := en_add (v-u) u
  have h₂ := en_add (w-v) v
  rw [sub_add_cancel] at h₁ h₂
  change energy w ≤ _
  linarith only [hu,hv,hw,h₁,h₂]

theorem online_range (a : Plan p d e) (hd : d ≤ 14) (ht : Table (pf P d) d (fe d e))
    (he : p.n*fe d e^2 ≤ (1/1000:ℝ)^2) (hs : Surrogate P)
    (hn : (p.n:ℝ) ≤ 32768) (hm : (p.mB:ℝ) ≤ 295) (hr : forwardLoss d ≤ 1)
    (c : Scalars P s γ K L) (r : Cert d I s)
    (hb : pre P + localCost s K L ≤ 162000000000000000) (hv : blockCap P ≤ 1)
    (z : Seeds P) (i : SpectralSampler.Row p) :
    InverseRange d (applyQ d I P (seedQ d P z) i) := by
  let w := seedQ d P z
  let v := blockMap d I P w
  let u := applyQ d I P w
  have hw : es w ≤ 295*(3*10^12) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => white_energy a ht he hs hn hr z j
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by simpa [SpectralSampler.Row,Params.mB] using hm)
      (by norm_num))
  have hx : es v ≤ 162000000000000000*(295*(3*10^12)) :=
    (forward_energyQ c r hb (by norm_num) w).trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  have hu : es (u-v) ≤ 32768*295 := by
    have hh := es_bound (u := u) (v := v) (M := 1) fun i j =>
      (round_blockQ d I P c.f w i j).trans hv
    rw [one_pow,mul_one] at hh
    exact hh.trans (mul_le_mul hn hm (Nat.cast_nonneg _) (by norm_num))
  have hh : es u ≤ 2*es (u-v) + 2*es v := by
    conv_lhs => rw [show u = (u-v)+v by abel]
    unfold es
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => en_add _ _
  apply inverse_range a hd
  exact (Finset.single_le_sum (f := fun j => energy (u j))
    (fun _ _ => en_pos _) (Finset.mem_univ i)).trans
    (show es u ≤ 10^33 by linarith only [hx,hu,hh])

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
