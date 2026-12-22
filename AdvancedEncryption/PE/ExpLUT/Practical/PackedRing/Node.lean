import PE.ExpLUT.Practical.PackedRing.Roots
import PE.ExpLUT.Practical.PackedRing.Reverse
import PE.ExpLUT.Practical.PackedRing.Shoup

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
def rootAt (m s : ℕ) := (psi m : ZMod m) ^ slotExponent s N

theorem half_power (h : Valid m) {g s : ℕ} (hl : d+(k+1)=15) (hg : g < 2^d)
    (hs : s < 2^(k+1)) :
    rootAt m (2^(k+1)*g+s) ^ (2^k) =
    (psi m : ZMod m)^exponent d g * (-1)^rev (k+1) s := by
  rw [rootAt,slotExponent,reverse_slot,exponent_eq hl hg,← pow_mul]
  have hr := rev_append d (k+1) g hs
  rw [hl] at hr
  have he : 2^(d+(k+1)) = N := by rw [hl];rfl
  rw [hr,show (2*(2^d*rev (k+1) s+rev d g)+1)*2^k =
    (2*rev d g+1)*2^k+N*rev (k+1) s by rw [← he,pow_add,pow_succ];ring,
    pow_add,pow_mul _ N,primitive h]

theorem child_power (h : Valid m) {g : ℕ} (hl : d+(k+1)=15) (hg : g < 2^d)
    (hi : i < 2^k) :
    rootAt m (2^k*(2*g)+i)^(2^k) = (psi m : ZMod m)^exponent d g ∧
    rootAt m (2^k*(2*g+1)+i)^(2^k) = -(psi m : ZMod m)^exponent d g := by
  have hu : i < 2^(k+1) := by rw [pow_succ];omega
  have hv : 2^k+i < 2^(k+1) := by rw [pow_succ];omega
  rw [show 2^k*(2*g)=2^(k+1)*g by rw [pow_succ];ring,
    show 2^k*(2*g+1)+i=2^(k+1)*g+(2^k+i) by rw [pow_succ];ring,
    half_power h hl hg hu,half_power h hl hg hv,(rev_half k hi).1,(rev_half k hi).2,
    pow_succ (-1 : ZMod m),pow_mul (-1 : ZMod m)]
  simp

def wt (m d g : ℕ) (inv : Bool) :=
  twiddle m (if inv then 65536-exponent d g else exponent d g)

theorem wt_prod (h : Valid m) (d g : ℕ) :
    (psi m : ZMod m)^exponent d g * (psi m:ZMod m)^(65536-exponent d g) = 1 := by
  have he : exponent d g < N := rev_bound _ _
  rw [← pow_add,Nat.add_sub_cancel' (by unfold N at he; omega),period h]

def splitC (m d g : ℕ) (u v : ℕ) : ℕ × ℕ :=
  let b := mul32 m v (wt m d g false)
  (plus m u b,minus m u b)

def joinC (m d g : ℕ) (u v : ℕ) : ℕ × ℕ :=
  (plus m u v,mul32 m (minus m u v) (wt m d g true))

variable {g : ℕ} {x y : ZMod m}

theorem split_rep (h : Valid m) (hx : Rep m a x) (hy : Rep m b y) (d g : ℕ) :
    Rep m (splitC m d g a b).1 (x+y*(psi m:ZMod m)^exponent d g) ∧
    Rep m (splitC m d g a b).2 (x-y*(psi m:ZMod m)^exponent d g) := by
  have hw := hy.times (twiddle_rep h (exponent d g)) h
  exact ⟨hx.plus hw h,hx.minus hw h⟩

theorem join_rep (h : Valid m) (hx : Rep m a x) (hy : Rep m b y) (d g : ℕ) :
    Rep m (joinC m d g a b).1 (x+y) ∧
    Rep m (joinC m d g a b).2 ((x-y)*(psi m:ZMod m)^(65536-exponent d g)) :=
  ⟨hx.plus hy h,(hx.minus hy h).times (twiddle_rep h _) h⟩

theorem undo (h : Valid m) (c : ZMod m)
    (ha : Rep m a (c*(x+y*(psi m:ZMod m)^exponent d g)))
    (hb : Rep m b (c*(x-y*(psi m:ZMod m)^exponent d g))) :
    Rep m (joinC m d g a b).1 (2*c*x) ∧ Rep m (joinC m d g a b).2 (2*c*y) := by
  obtain ⟨h₁,h₂⟩ := join_rep h ha hb d g
  rw [show 2*c*x = c*(x+y*(psi m:ZMod m)^exponent d g)+c*(x-y*(psi m:ZMod m)^exponent d g) by ring]
  refine ⟨h₁,?_⟩
  convert h₂ using 1
  conv_lhs => rw [← mul_one (2*c*y),← wt_prod h d g]
  ring

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
