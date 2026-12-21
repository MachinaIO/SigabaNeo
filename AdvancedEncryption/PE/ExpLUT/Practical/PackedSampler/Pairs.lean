import PE.ExpLUT.Practical.PackedSampler.Base

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

def mask (k i : ℕ) := i &&& (2^k-1)
def low (k i : ℕ) := 2*i-mask k i
def high (k i : ℕ) := low k i+2^k
def owner (k j : ℕ) := j/2^(k+1)*2^k+j%2^k

theorem split_lane (k i : ℕ) :
    mask k i=i%2^k ∧ low k i=i/2^k*2^(k+1)+i%2^k := by
  rw [low,mask,Nat.and_two_pow_sub_one_eq_mod,pow_succ,← Nat.mul_assoc]
  have h := Nat.div_add_mod' i (2^k)
  exact ⟨rfl,by omega⟩

theorem ownership (k i : ℕ) :
    owner k (low k i)=i ∧ owner k (high k i)=i ∧ low k i<high k i := by
  have hi := Nat.mod_lt i (by positivity : 0<2^k)
  have h₁ := recover_lane (b:=i/2^k) hi (by decide : 0<2)
  have h₂ := recover_lane (b:=i/2^k) hi (by decide : 1<2)
  simp only [zero_mul,one_mul,add_zero] at h₁ h₂
  simp only [high,(split_lane k i).2,owner,h₁.1,h₁.2,h₂.1,h₂.2,Nat.div_add_mod',
    Nat.lt_add_of_pos_right (show 0<2^k by positivity),and_self]

theorem touches (k j : ℕ) : j=low k (owner k j) ∨ j=high k (owner k j) := by
  have hm := Nat.mod_lt j (by positivity : 0<2^k)
  have h := (calendar_lane (b:=j/2^(k+1)) hm).2.1
  change j = 2*(j/2^(k+1)*2^k+j%2^k)-_ ∨ j= 2*(j/2^(k+1)*2^k+j%2^k)-_+2^k
  simp only [mask,owner,h]
  have hd := Nat.div_add_mod' j (2^(k+1))
  have hh := Nat.mod_lt j (by positivity : 0<2^(k+1))
  have he := Nat.mod_mod_of_dvd j (pow_dvd_pow 2 (show k≤k+1 by omega))
  by_cases hb : j%2^(k+1)<2^k
  · rw [Nat.mod_eq_of_lt hb] at he;omega
  · have hl : j%2^(k+1)-2^k<2^k := by rw [pow_succ] at *;omega
    have hh' : (j%2^(k+1))%2^k=j%2^(k+1)-2^k := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt hl]
    omega

theorem pair_disjoint (k : ℕ) (hi : a=low k i ∨ a=high k i)
    (hj : a=low k j ∨ a=high k j) : i=j := by
  have h (b) (he : a=low k b ∨ a=high k b) : owner k a=b := by
    rcases he with h|h <;> rw [h];exact (ownership k b).1;exact (ownership k b).2.1
  exact (h i hi).symm.trans (h j hj)

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
