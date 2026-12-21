import PE.ExpLUT.Practical.PackedRing.Safety

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
/-- DIF/DIT host fallback. The span-n twists are isolated here so that
they can also be used with the non-packed Ring::transform schedule. -/
def expH (k j : ℕ) := j <<< (15-k)
def negExp (e : ℕ) := (65536-e) &&& 65535

def pairH (m k : ℕ) (inv : Bool) (j u v : ℕ) : ℕ × ℕ :=
  let e := expH k j
  let w := twiddle m (if inv then negExp e else e)
  let y := if inv then mul64 m v w else v
  let delta := minus m u y
  (plus m u y,if inv then delta else mul64 m delta w)

def layerH (m k : ℕ) (inv : Bool) (x : Row) : Row := fun i =>
  let g := i / 2^(k+1)
  let j := i % 2^(k+1)
  let q := base k g + j % 2^k
  let z := pairH m k inv (j%2^k) (x q) (x (q+2^k))
  if j < 2^k then z.1 else z.2

def dif (m : ℕ) : ℕ → Row → Row
  | 0,x => x
  | k+1,x => dif m k (layerH m k false x)
def dit (m : ℕ) : ℕ → Row → Row
  | 0,x => x
  | k+1,x => layerH m k true (dit m k x)

def twist (m : ℕ) (x : Row) : Row := fun i => mul64 m (x i) (twiddle m i)
def untwist (m i a : ℕ) := mul64 m (mul64 m a (inverse m N)) (twiddle m (negExp i))
def hostForward (m : ℕ) (x : Row) := dif m 15 (twist m x)
def hostInverse (m : ℕ) (x : Row) : Row := fun i => untwist m i (dit m 15 x i)

theorem layerH_eq (x : Row) (inv : Bool) (g : ℕ) (hi : i < 2^(k+1)) :
    layerH m k inv x (base k g+i) =
      let q := base k g+i%2^k
      let z := pairH m k inv (i%2^k) (x q) (x (q+2^k))
      if i < 2^k then z.1 else z.2 := by
  simp only [layerH,base,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,
    Nat.mul_add_div (show 0 < 2^(k+1) by positivity),Nat.div_eq_of_lt hi,add_zero]

theorem layerH_pair (x : Row) (inv : Bool) (g : ℕ) (hi : i < 2^k) :
    (layerH m k inv x (base k g+i),layerH m k inv x (base k g+i+2^k)) =
    pairH m k inv i (x (base k g+i)) (x (base k g+i+2^k)) := by
  rw [layerH_eq _ _ _ (show i < 2^(k+1) by rw [pow_succ];omega),add_assoc,
    layerH_eq _ _ _ (show i+2^k < 2^(k+1) by rw [pow_succ];omega)]
  simp only [Nat.add_mod_right,Nat.mod_eq_of_lt hi,ite_eq_left hi,
    ite_eq_right (show ¬i+2^k<2^k by omega),add_assoc]

theorem exp_bound (hk : k < 15) (hi : i < 2^k) : expH k i < N := by
  rw [expH,Nat.shiftLeft_eq]
  have h := Nat.mul_lt_mul_of_pos_right hi (by positivity : 0 < 2^(15-k))
  rw [← pow_add,Nat.add_sub_of_le hk.le] at h;exact h

theorem neg_exp (hi : i < N) :
    negExp i = ((2^64-i) &&& 65535) ∧ negExp i < 65536 ∧
    (i ≠ 0 → negExp i = 65536-i) := by
  unfold N at hi
  rw [negExp,show 65535 = 2^16-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨by omega,by omega,fun hi' => by omega⟩

theorem cancel_exp (hm : Valid m) (hi : i < N) :
    (psi m:ZMod m)^i*(psi m:ZMod m)^negExp i = 1 := by
  by_cases he : i=0
  · rw [he,show negExp 0=0 by decide,pow_zero,one_mul]
  rw [(neg_exp hi).2.2 he,← pow_add,Nat.add_sub_cancel' (by unfold N at *;omega),period hm]

variable {u v : ZMod m}

theorem dif_pair (hm : Valid m) (ha : Rep m a u) (hb : Rep m b v) (k j : ℕ) :
    Rep m (pairH m k false j a b).1 (u+v) ∧
      Rep m (pairH m k false j a b).2 ((u-v)*(psi m:ZMod m)^expH k j) :=
  by
    simp only [pairH,Bool.false_eq_true,ite_false]
    exact ⟨ha.plus hb hm,(ha.minus hb hm).wide (twiddle_rep hm (expH k j)) hm⟩

theorem dit_pair (hm : Valid m) (ha : Rep m a u) (hb : Rep m b v) (k j : ℕ) :
    Rep m (pairH m k true j a b).1 (u+v*(psi m:ZMod m)^negExp (expH k j)) ∧
      Rep m (pairH m k true j a b).2 (u-v*(psi m:ZMod m)^negExp (expH k j)) :=
  by
    simp only [pairH,ite_true]
    have hv := hb.wide (twiddle_rep hm (negExp (expH k j))) hm
    exact ⟨ha.plus hv hm,ha.minus hv hm⟩

def phase (m d g i : ℕ) := (psi m:ZMod m)^((2*rev d g+1)*i)

theorem phase_step {g : ℕ} (hl : d+(k+1)=15) (hg : g < 2^d) (i : ℕ) :
    phase m d g (2^k+i) = (psi m:ZMod m)^exponent d g * phase m d g i ∧
    phase m (d+1) (2*g) i = phase m d g i ∧
    phase m (d+1) (2*g+1) i = phase m d g i * (psi m:ZMod m)^expH k i := by
  simp only [phase,expH,Nat.shiftLeft_eq,exponent_eq hl hg,rev_succ d (2*g),rev_succ d (2*g+1),
    show 2*g%2=0 by omega,show (2*g+1)%2=1 by omega,show 2*g/2=g by omega,
    show (2*g+1)/2=g by omega,show 15-k=d+1 by omega,mul_one,mul_zero,zero_add,
    mul_add,pow_add,pow_succ]
  constructor
  · trivial
  exact ⟨trivial,by rw [← pow_add];congr 1;ring⟩

def Phase (m k d g : ℕ) (x y : Row) :=
  ∀ j < 2^k, Rep m (x (2^k*g+j)) ((y j:ZMod m)*phase m d g j)

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
