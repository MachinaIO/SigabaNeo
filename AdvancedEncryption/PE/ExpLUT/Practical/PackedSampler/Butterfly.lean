import PE.ExpLUT.Practical.PackedSampler.FFT
import PE.ExpLUT.Practical.PackedSampler.Pairs

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

theorem even_divisor (hk : k<15) (n : ℕ) : 2^k ∣ n*N/2 := by
  rw [show n*N/2=n*2^14 by unfold N;omega]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

theorem pair_range (hk : k<15) (hi : i<n*N/2) :
    low k i < high k i ∧ high k i < n*N := by
  have he := Nat.div_mul_cancel (even_divisor hk n)
  have hd : i/2^k < n*N/2/2^k := by
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [he];exact hi)
  have hh := Nat.mul_le_mul_right (2^k) hd
  have hr := Nat.mod_lt i (by positivity : 0<2^k)
  rw [he,Nat.succ_mul] at hh
  refine ⟨(ownership k i).2.2,?_⟩
  rw [high,(split_lane ..).2,pow_succ,← Nat.mul_assoc]
  unfold N at *;omega

theorem lane_range (hk : k<15) (hj : j<n*N) : owner k j<n*N/2 := by
  have hm := Nat.mod_lt j (by positivity : 0<2^k)
  have he := Nat.div_mul_cancel (even_divisor hk n)
  have hd : j/2^(k+1)<n*N/2/2^k := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    rw [pow_succ,← Nat.mul_assoc,he];unfold N at *;omega
  have hh := Nat.mul_le_mul_right (2^k) hd
  rw [he,Nat.succ_mul] at hh
  unfold owner;omega

theorem root_index (k i : ℕ) :
    mask k i*(2*N/2^(k+1))<2*N := by
  rw [(split_lane ..).1]
  have hi := Nat.mod_lt i (by positivity : 0<2^k)
  have hh := Nat.mul_le_mul_right (2*N/2^(k+1)) hi.le
  have he := Nat.div_mul_le_self (2*N) (2^(k+1))
  rw [Nat.mul_comm _ (2^(k+1)),pow_succ',Nat.mul_assoc] at he
  rw [pow_succ'] at hh ⊢
  unfold N at *;omega

def butterfly (inv : Bool) (x : RowC) (k i : ℕ) :=
  let z := tableC N 14 (mask k i*(2*N/2^(k+1)))
  let y := (x (high k i)).times (if inv then z.star else z)
  ((x (low k i)).plus y,(x (low k i)).minus y)

theorem pair_result (inv : Bool) (x : RowC) (k i : ℕ) :
    butterfly inv (passes inv x k) k i =
      (passes inv x (k+1) (low k i), passes inv x (k+1) (high k i)) := by
  have h := lane_arithmetic (b:=i/2^k) (stageRoots N 14 inv) (reorder inv x)
    (Nat.mod_lt i (by positivity : 0<2^k))
  simp only [Nat.div_add_mod'] at h
  exact Prod.ext h.1.symm h.2.symm

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
