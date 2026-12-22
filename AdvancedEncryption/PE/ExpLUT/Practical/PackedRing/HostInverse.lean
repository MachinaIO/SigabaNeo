import PE.ExpLUT.Practical.PackedRing.HostPhase

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {x y z : Row} {g : ℕ}

theorem undoH (hm : Valid m) (hk : k < 15) (hi : i < 2^k) {a b c : ZMod m} {u v : ℕ}
    (ha : Rep m u (c*(a+b))) (hb : Rep m v (c*((a-b)*(psi m:ZMod m)^expH k i))) :
    Rep m (pairH m k true i u v).1 (2*c*a) ∧ Rep m (pairH m k true i u v).2 (2*c*b) := by
  obtain ⟨h₁,h₂⟩ := dit_pair hm ha hb k i
  rw [mul_assoc c ((a-b)*_),mul_assoc (a-b),cancel_exp hm (exp_bound hk hi),mul_one] at h₁ h₂
  exact ⟨by convert h₁ using 1;ring,by convert h₂ using 1;ring⟩

theorem phase_dit (hp : Phase m k d g x y) (hm : Valid m) (hl : d+k=15)
    (hg : g < 2^d) (hy : Fits m (2^k) y) (hi : i < 2^k)
    (hz : ∀ j < 2^k, z (2^k*g+j) = dif m k x (2^k*g+j)) :
    Rep m (dit m k z (2^k*g+i)) ((2:ZMod m)^k * x (2^k*g+i)) := by
  induction k generalizing x y d g i with
  | zero => rw [dit,hz _ hi,dif,pow_zero (2:ZMod m),one_mul (x _ : ZMod m)];exact ⟨(hp i hi).fit,rfl⟩
  | succ k ih =>
    obtain ⟨ha,hb⟩ := hp.split hm hl hg hy
    have hj := Nat.mod_lt i (by positivity : 0 < 2^k)
    have hu := ih ha (by omega) (by rw [pow_succ];omega) (hy.left hm d g) hj
      (by intro j h;rw [base_left];exact hz _ (by rw [pow_succ];omega))
    have hv := ih hb (by omega) (by rw [pow_succ];omega) (hy.right hm d g) hj
      (by intro j h;rw [base_right,add_assoc];exact hz _ (by rw [pow_succ];omega))
    rw [base_left] at hu
    rw [base_right,add_right_comm] at hv
    have ha' := (hp (i%2^k) (by rw [pow_succ];omega)).fit
    have hb' := (hp (i%2^k+2^k) (by rw [pow_succ];omega)).fit
    rw [← add_assoc] at hb'
    obtain ⟨h₁,h₂⟩ := dif_pair hm ⟨ha',rfl⟩ ⟨hb',rfl⟩ k (i%2^k)
    have he := layerH_pair (m := m) x false g hj
    rw [← show 2^(k+1)*g = base k g by rfl] at he
    rw [← he] at h₁ h₂
    dsimp only at h₁ h₂
    rw [← show 2^(k+1)*g = base k g by rfl,h₁.eq] at hu
    rw [← show 2^(k+1)*g = base k g by rfl,h₂.eq] at hv
    have hr := undoH hm (by omega : k < 15) hj hu hv
    rw [dit,show 2^(k+1)*g=base k g by rfl,layerH_eq _ _ _ hi,pow_succ' (2:ZMod m)]
    dsimp only
    split
    · rename_i h
      simpa only [Nat.mod_eq_of_lt h,base] using hr.1
    · have he' : i%2^k+2^k=i := by
        rw [pow_succ] at hi
        rw [Nat.mod_eq_sub_mod (by omega : 2^k ≤ i),Nat.mod_eq_of_lt (show i-2^k<2^k by omega)]
        omega
      simpa only [add_assoc,he',base] using hr.2

theorem Slots.host {A : PolyM m} (hz : Slots m z A) (hm : Valid m) :
    Coeff m (hostInverse m z) A := by
  have hx := words_rep hm A
  have ht := twisted hm hx.fits
  intro j
  have hr := phase_dit ht hm rfl (by decide) hx.fits j.isLt (z := z)
    (by intro i hi;rw [mul_zero,zero_add]
        exact (hz ⟨i,hi⟩).val.symm.trans (hx.host hm ⟨i,hi⟩).val)
  rw [mul_zero,zero_add,show (2:ZMod m)^15 = ↑N by norm_num [N]] at hr
  have hw := (hr.wide (inverse_rep hm (coprimeN hm)) hm).wide (twiddle_rep hm (negExp j.val)) hm
  rw [mul_right_comm (N:ZMod m),ZMod.coe_mul_inv_eq_one _ (coprimeN hm),one_mul,twist,
    ((hx j).wide (twiddle_rep hm j) hm).eq,mul_assoc,cancel_exp hm j.isLt,mul_one] at hw
  exact hw

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
