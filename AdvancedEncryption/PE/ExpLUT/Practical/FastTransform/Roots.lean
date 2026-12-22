import PE.ExpLUT.Practical.FastTransform.Path

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

/-- The transform reads the first N of the 2N entries of makeRoots. -/
def roots (n d i : ℕ) := Complex.I^(i/(n/2))*power (i%(n/2)) (primitive d)

def tw (n : ℕ) (r : RowData) (k i : ℕ) := r (i*(2*n / 2^(k+1)))

def starRow (r : RowData) : RowData := fun i => conj (r i)

def Fits (n : ℕ) (r : RowData) (z : ℂ) (e : ℝ) : Prop :=
  z^n = -1 ∧ ‖z‖ = 1 ∧ ∀ i < n, ‖r i - z^i‖ ≤ e

variable {r : RowData} {z : ℂ} {e : ℝ}

theorem Fits.star (h : Fits n r z e) : Fits n (starRow r) (conj z) e := by
  refine ⟨by rw [← map_pow,h.1];simp,by rw [Complex.norm_conj,h.2.1],fun i hi => ?_⟩
  rw [starRow,← map_pow,← map_sub,Complex.norm_conj]
  exact h.2.2 i hi

theorem fits_profile (ht : Table P d e) (hr : P.roots = quantizedRoots p d) :
    Fits p.n (roots p.n d) (exactRoot d) e := by
  refine ⟨by simpa [freq] using freq_antiperiod ht.size 0,unit_root _,?_⟩
  intro i hi
  let j : Fin p.n := ⟨0,by rw [ht.size];positivity⟩
  have h := ht.near j ⟨i,hi⟩
  rw [factor_root ht.size,hr] at h
  simpa [quantizedRoots,j,Nat.mod_eq_of_lt (by omega : i < 2*p.n),roots] using h

theorem Fits.network (h : Fits n r z e) (hd : 2^d ∣ n) :
    Accurate (tw n r) e d (z^(2*(n/2^d))) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    let l := n / 2^(d+1)
    have hn : 2^(d+1)*l = n := Nat.mul_div_cancel' hd
    have hu : n/2^d = 2*l := by
      conv_lhs => rw [← hn,pow_succ,mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
    have hm : (z^(2*l))^(2^d) = -1 := by
      rw [← pow_mul,show 2*l*2^d = n by rw [← hn,pow_succ];ring]
      exact h.1
    have hv (i : ℕ) (hi : i < 2^d) :
        ‖tw n r d i - (z^(2*l))^i‖ ≤ e := by
      have hi' : i*(2*l) < n := by
        have hl : 0 < l := by
          by_contra! hl
          have h0 : n = 0 := by rw [←hn,show l = 0 by omega,mul_zero]
          have hh := h.1
          rw [h0,pow_zero] at hh
          norm_num at hh
        have hh := Nat.mul_lt_mul_of_pos_right hi (show 0 < 2*l by omega)
        rwa [show 2^d*(2*l) = n by rw [←hn,pow_succ,mul_assoc]] at hh
      rw [tw,pow_succ' 2 d,Nat.mul_div_mul_left _ _ (by decide),hu,← pow_mul,mul_comm (2*l)]
      exact h.2.2 _ hi'
    rw [Accurate]
    refine ⟨?_,hm,?_⟩
    · intro j hj
      rw [pow_succ] at hj
      by_cases hj' : j < 2^d
      · rw [phase,ite_eq_left hj', Nat.mod_eq_of_lt hj']
        exact hv _ hj'
      · obtain ⟨i,hi,rfl⟩ : ∃ i, i < 2^d ∧ j = i + 2^d := ⟨j-2^d,by omega,by omega⟩
        change ‖_ - (z^(2*l))^(i+2^d)‖ ≤ e
        rw [phase,ite_eq_right (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt hi,pow_add,hm,
          mul_neg_one,neg_sub_neg,norm_sub_rev]
        exact hv i hi
    · have hh := ih ((pow_dvd_pow 2 (Nat.le_succ d)).trans hd)
      rw [hu,show 2*(2*l)=(2*l)*2 by ring,pow_mul] at hh
      exact hh

theorem Fits.full (h : Fits n r z e) (hd : n = 2^d) :
    Accurate (tw n r) e d (z^2) := by
  subst n
  simpa [Nat.div_self (show 0 < 2^d by positivity)] using h.network (d := d) dvd_rfl

theorem Fits.norm (h : Fits n r z e) (he : e ≤ 1/1000) {i : ℕ} (hi : i < n) :
    ‖r i‖ ≤ 1.001 := by
  have hu : ‖z^i‖ = 1 := by simp [norm_pow,h.2.1]
  linarith [norm_sub_norm_le (r i) (z^i),h.2.2 i hi]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
