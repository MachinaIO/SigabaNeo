import SigabaNeoStd.Circuit.Direct.Arrays

/-! Cyclic rotation of a canonical Mersenne residue. A nonzero-width
canonical word cannot rotate into the redundant all-ones zero. -/
namespace SigabaNeo.Circuit.Direct.Mersenne
open Block
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {k i j : Nat}

theorem pow_k (k : Nat) : (2 : Z k)^k = 1 := by
  have e : Q k + 1 = 2^k := Nat.sub_add_cancel (Nat.two_pow_pos _)
  calc
    (2 : Z k)^k = ((2^k : Nat) : Z k) := by simp
    _ = ((Q k + 1 : Nat) : Z k) := by rw [e]
    _ = 1 := by rw [Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]

theorem pow_residue {k : Nat} (b : Nat) : (2 : Z k)^b = 2^(b%k) := by
  conv_lhs => rw [← Nat.mod_add_div b k,pow_add,pow_mul,pow_k,one_pow,mul_one]

theorem val_one (hk : 1 < k) : (1 : Z k).val = 1 := by
  have h := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  have : Fact (1 < Q k) := ⟨by unfold Q;omega⟩
  exact ZMod.val_one _

theorem val_pow (hk : 1 < k) (hi : i < k) : ((2 : Z k)^i).val = 2^i := by
  have h : 2^i ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have e : 2^k = 2^(k-1)*2 := by rw [← Nat.pow_succ,show (k-1).succ = k by omega]
  have hp := Nat.one_lt_two_pow (n := k-1) (by omega)
  rw [show (2 : Z k)^i = ((2^i : Nat) : Z k) by simp,ZMod.val_natCast,
    Nat.mod_eq_of_lt (by unfold Q;omega)]

theorem pow_bit (b : Nat) (hi : i < k) :
    ((2 : Z k)^b).val.testBit i = decide (1 < k ∧ i = b%k) := by
  have hk := Nat.zero_lt_of_lt hi
  by_cases h : 1 < k
  · rw [pow_residue,val_pow h (Nat.mod_lt _ hk),Nat.testBit_two_pow]
    simp [h,eq_comm]
  · have := nz hk
    have hq : Q k = 1 := by rw [show k = 1 by omega];rfl
    have e := ZMod.val_lt ((2 : Z k)^b)
    rw [show ((2 : Z k)^b).val = 0 by omega]
    simp [h]

private theorem swap_lt {u v A B : Nat} (hu : u < A) (hv : v < B)
    (h : B*u+v < A*B-1) : A*v+u < A*B-1 := by
  have h₁ := Nat.mul_le_mul_left A hv
  rw [Nat.mul_succ] at h₁
  by_cases ha : u+1 = A
  · have hv' : v+2 ≤ B := by
      by_contra! he
      have : v+1 = B := by omega
      rw [← ha,Nat.succ_mul] at h
      rw [Nat.mul_comm B u] at h
      omega
    have ha' := Nat.mul_le_mul_left A hv'
    rw [Nat.mul_add,Nat.mul_two] at ha'
    omega
  · omega

theorem rotate_bit (a : Z k) (hj : j ≤ k) (hi : i < k) :
    (a*2^j).val.testBit i = a.val.testBit ((i+k-j)%k) := by
  have hk := Nat.zero_lt_of_lt hi
  have := nz hk
  let lo := a.val % 2^(k-j)
  let up := a.val / 2^(k-j)
  have e : 2^j * 2^(k-j) = 2^k := by rw [← pow_add,Nat.add_sub_of_le hj]
  have h : 2^(k-j)*up + lo = a.val := Nat.div_add_mod _ _
  have hu : up < 2^j := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (e.symm ▸ (ZMod.val_lt a).trans (width k))
  have hl : lo < 2^(k-j) := Nat.mod_lt _ (by positivity)
  have hv := swap_lt hu hl (by rw [h,e];exact ZMod.val_lt a)
  rw [e] at hv
  have d : (2 : Z k)^(k-j)*2^j = 1 := by rw [← pow_add,Nat.sub_add_cancel hj,pow_k]
  have hx : a*2^j = ((2^j*lo+up : Nat) : Z k) := by
    have hc := congrArg (Nat.cast (R := Z k)) h
    rw [ZMod.natCast_zmod_val] at hc
    rw [← hc]
    push_cast
    linear_combination (up : Z k) * d
  rw [hx,ZMod.val_natCast,Nat.mod_eq_of_lt hv,Nat.testBit_two_pow_mul_add _ hu]
  split
  · rename_i hij
    rw [Nat.mod_eq_of_lt (by omega : i+k-j < k)]
    exact (Nat.testBit_div_two_pow a.val i).trans (by rw [show i+(k-j)=i+k-j by omega])
  · rename_i hij
    rw [show i+k-j = k+(i-j) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    simp [lo,Nat.testBit_mod_two_pow,show i-j<k-j by omega]

end SigabaNeo.Circuit.Direct.Mersenne
