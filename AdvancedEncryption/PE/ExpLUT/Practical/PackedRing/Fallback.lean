import PE.ExpLUT.Practical.PackedRing.HostInverse

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
/-- calendar_ring.cuh fuses the twists into the only span-N layer. -/
def cpuPair (m k : ℕ) (inv : Bool) (j u v : ℕ) :=
  let x := if !inv && k==14 then mul64 m u (twiddle m j) else u
  let y := if !inv && k==14 then mul64 m v (twiddle m (j+2^k)) else v
  let z := pairH m k inv j x y
  if inv && k==14 then
    (untwist m j z.1,mul64 m (mul64 m z.2 (inverse m N)) (twiddle m (65536-j-2^k)))
  else z

def fused (m : ℕ) (inv : Bool) (x : Row) : Row := fun i =>
  let j := i%2^14
  let z := cpuPair m 14 inv j (x j) (x (j+2^14))
  if i < 2^14 then z.1 else z.2

def cpuForward (m : ℕ) (x : Row) := dif m 14 (fused m false x)
def cpuInverse (m : ℕ) (x : Row) := fused m true (dit m 14 x)

theorem cpu_middle (hk : k < 14) (inv : Bool) (j u v : ℕ) :
    cpuPair m k inv j u v = pairH m k inv j u v := by
  simp [cpuPair,hk.ne]

theorem cpu_address {g : ℕ} (hk : k < 15) (hi : i < 2^k) :
    let a := 2^k*g+i
    let j := a &&& (2^k-1)
    j=i ∧ 2*a-j=base k g+i ∧ expH k i < N ∧ negExp (expH k i) < 65536 := by
  simp only [Nat.and_two_pow_sub_one_eq_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  exact ⟨trivial,by unfold base;rw [pow_succ];ring_nf;omega,exp_bound hk hi,(neg_exp (exp_bound hk hi)).2.1⟩

theorem layer_bound (hk : k < 15) (hi : i < N) :
    let a := base k (i/2^(k+1)) + i%2^(k+1)%2^k
    a < N ∧ a+2^k < N := by
  unfold base N at *
  interval_cases k <;> omega

variable {x y : Row}

theorem dif_ext (hk : k ≤ 15) (he : ∀ i < N, x i = y i) (hi : i < N) :
    dif m k x i = dif m k y i := by
  induction k generalizing x y with
  | zero => exact he i hi
  | succ k ih =>
    rw [dif,dif]
    apply ih (by omega)
    intro j hj
    obtain ⟨h₁,h₂⟩ := layer_bound (show k < 15 from hk) hj
    simp only [layerH,he _ h₁,he _ h₂]

theorem layer_top (x : Row) (inv : Bool) (hi : i < N) :
    layerH m 14 inv x i =
    let j := i%2^14
    let z := pairH m 14 inv j (x j) (x (j+2^14))
    if i < 2^14 then z.1 else z.2 := by
  have h := layerH_eq (m := m) (k := 14) x inv 0 hi
  simpa only [base,mul_zero,zero_add] using h

theorem cpu_forward (x : Row) (hi : i < N) : cpuForward m x i = hostForward m x i := by
  conv_rhs => rw [hostForward,show 15=14+1 by rfl,dif]
  rw [cpuForward]
  apply dif_ext (by decide) _ hi
  intro j hj
  rw [layer_top _ _ hj]
  simp only [fused,cpuPair,twist,Bool.not_false,beq_self_eq_true,Bool.and_true,
    Bool.false_eq_true,ite_true,ite_false]

theorem cpu_inverse (x : Row) (hi : i < N) : cpuInverse m x i = hostInverse m x i := by
  have hn : negExp (i%2^14+2^14) = 65536-i%2^14-2^14 := by
    rw [(neg_exp (by unfold N;omega : i%2^14+2^14 < N)).2.2 (by omega)];omega
  rw [hostInverse,show 15=14+1 by rfl,dit,layer_top _ _ hi,cpuInverse]
  simp only [fused,cpuPair,Bool.not_true,beq_self_eq_true,Bool.and_true,Bool.false_eq_true,
    ite_true,ite_false]
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt h]
  · have hi' : i%2^14+2^14=i := by unfold N at *;omega
    rw [hi'] at hn
    simp only [untwist,hn]

theorem Fits.layerH (hx : Fits m N x) (hm : Valid m) (hk : k < 15) (inv : Bool) :
    Fits m N (PackedRing.layerH m k inv x) := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := layer_bound hk hi
  have ha : Rep m _ _ := ⟨hx _ h₁,rfl⟩
  have hb : Rep m _ _ := ⟨hx _ h₂,rfl⟩
  have hh := dif_pair hm ha hb k (i%2^(k+1)%2^k)
  have ht := dit_pair hm ha hb k (i%2^(k+1)%2^k)
  simp only [PackedRing.layerH]
  cases inv
  · split
    · exact hh.1.fit
    · exact hh.2.fit
  · split
    · exact ht.1.fit
    · exact ht.2.fit

theorem Fits.host (hx : Fits m N x) (hm : Valid m) (hk : k ≤ 15) :
    Fits m N (dif m k x) ∧ Fits m N (dit m k x) := by
  induction k generalizing x with
  | zero => exact ⟨hx,hx⟩
  | succ k ih =>
    exact ⟨(ih (hx.layerH hm hk false) (by omega)).1, (ih hx (by omega)).2.layerH hm hk true⟩

theorem host_cuda (hm : Valid m) (hx : Fits m N x) (hi : i < N) :
    cpuForward m x i = cudaForward m x i ∧ cpuInverse m x i = cudaInverse m x i := by
  obtain ⟨A,ha⟩ := all_slots hm hx
  rw [cpu_forward _ hi,host_forward hm hx hi,cuda_forward _ hi,cpu_inverse _ hi]
  exact ⟨rfl,(ha.host hm ⟨i,hi⟩).val.symm.trans (ha.cuda hm ⟨i,hi⟩).val⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
