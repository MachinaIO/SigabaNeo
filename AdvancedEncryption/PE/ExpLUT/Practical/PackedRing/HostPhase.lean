import PE.ExpLUT.Practical.PackedRing.Host

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {x y : Row} {g : ℕ}
theorem Phase.split (hp : Phase m (k+1) d g x y) (hm : Valid m) (hl : d+(k+1)=15)
    (hg : g < 2^d) (hy : Fits m (2^(k+1)) y) :
    Phase m k (d+1) (2*g) (layerH m k false x) (lo m d g k y) ∧
    Phase m k (d+1) (2*g+1) (layerH m k false x) (hi m d g k y) := by
  have both (j) (hj : j < 2^k) :
      Rep m (layerH m k false x (base k g+j)) ((lo m d g k y j:ZMod m)*phase m (d+1) (2*g) j) ∧
      Rep m (layerH m k false x (base k g+j+2^k)) ((hi m d g k y j:ZMod m)*phase m (d+1) (2*g+1) j) := by
    have hp' := hp (2^k+j) (by rw [pow_succ];omega)
    rw [← add_assoc,add_right_comm] at hp'
    obtain ⟨h₁,h₂⟩ := dif_pair hm (hp j (by rw [pow_succ];omega)) hp' k j
    obtain ⟨h₃,h₄⟩ := hy.halves hm d g hj
    obtain ⟨ha,hb,hc⟩ := phase_step (m := m) hl hg j
    rw [h₃.eq,h₄.eq,hb,hc]
    rw [ha] at h₁ h₂
    have he := layerH_pair (m := m) x false g hj
    unfold base at he ⊢
    rw [← he] at h₁ h₂
    constructor
    · convert h₁ using 1;ring
    · convert h₂ using 1;ring
  constructor
  · intro j hj;rw [base_left];exact (both j hj).1
  · intro j hj;rw [base_right,add_right_comm];exact (both j hj).2

theorem phase_dif (hp : Phase m k d g x y) (hm : Valid m) (hl : d+k=15)
    (hg : g < 2^d) (hy : Fits m (2^k) y) (hi : i < 2^k) :
    dif m k x (2^k*g+i) = ct m k d g y i := by
  induction k generalizing x y i d g with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    have he := hp 0 hi
    simp only [phase,mul_zero,pow_zero,mul_one] at he
    exact he.val.symm.trans (ZMod.val_natCast_of_lt (hy _ hi))
  | succ k ih =>
    obtain ⟨ha,hb⟩ := hp.split hm hl hg hy
    rw [dif,ct]
    dsimp only
    rw [pow_succ] at hi
    split
    · rename_i he
      have h := ih ha (by omega) (by rw [pow_succ];omega) (hy.left hm d g) he
      rw [base_left] at h;exact h
    · have h := ih hb (by omega) (by rw [pow_succ];omega) (hy.right hm d g) (show i-2^k < 2^k by omega)
      rw [base_right,add_assoc,Nat.add_sub_of_le (by omega)] at h
      exact h

theorem twisted (hm : Valid m) (hx : Fits m N x) : Phase m 15 0 0 (twist m x) x := by
  intro i hi
  rw [mul_zero,zero_add,phase,rev_zero,mul_zero,zero_add,one_mul]
  exact (show Rep m (x i) (x i:ZMod m) from ⟨hx _ hi,rfl⟩).wide (twiddle_rep hm i) hm

theorem host_forward (hm : Valid m) (hx : Fits m N x) (hi : i < N) :
    hostForward m x i = forward m x i := by
  have h := phase_dif (twisted hm hx) hm rfl (by decide) hx hi
  rw [mul_zero,zero_add] at h;exact h

theorem Coeff.host {A : PolyM m} (hx : Coeff m x A) (hm : Valid m) :
    Slots m (hostForward m x) A := by
  intro i
  rw [host_forward hm hx.fits i.isLt]
  exact hx.forward hm i

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
