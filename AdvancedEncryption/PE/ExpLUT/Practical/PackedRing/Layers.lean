import PE.ExpLUT.Practical.PackedRing.Transform

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
def base (k g : ℕ) := 2^(k+1)*g

def layer (m k : ℕ) (inv : Bool) (x : Row) : Row := fun i =>
  let g := i / 2^(k+1)
  let j := i % 2^(k+1)
  let q := base k g + j % 2^k
  let z := (if inv then joinC else splitC) m (14-k) g (x q) (x (q+2^k))
  if j < 2^k then z.1 else z.2

def runCT (m : ℕ) : ℕ → Row → Row
  | 0,x => x
  | k+1,x => runCT m k (layer m k false x)
def runGS (m : ℕ) : ℕ → Row → Row
  | 0,x => x
  | k+1,x => layer m k true (runGS m k x)

theorem layer_eq (x : Row) (inv : Bool) (g : ℕ) (hi : i < 2^(k+1)) :
    layer m k inv x (base k g+i) =
      let q := base k g+i%2^k
      let z := (if inv then joinC else splitC) m (14-k) g (x q) (x (q+2^k))
      if i < 2^k then z.1 else z.2 := by
  simp only [layer,base,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,
    Nat.mul_add_div (show 0 < 2^(k+1) by positivity),Nat.div_eq_of_lt hi,add_zero]

theorem layer_pair (x : Row) (inv : Bool) (g : ℕ) (hi : i < 2^k) :
    (layer m k inv x (base k g+i),layer m k inv x (base k g+i+2^k)) =
    (if inv then joinC else splitC) m (14-k) g (x (base k g+i)) (x (base k g+i+2^k)) := by
  rw [layer_eq _ _ _ (show i < 2^(k+1) by rw [pow_succ];omega),add_assoc,
    layer_eq _ _ _ (show i+2^k < 2^(k+1) by rw [pow_succ];omega)]
  simp only [Nat.add_mod_right,Nat.mod_eq_of_lt hi,ite_eq_left hi,
    ite_eq_right (show ¬i+2^k<2^k by omega),add_assoc]

theorem base_left (k g : ℕ) : 2^k*(2*g) = base k g := by rw [base,pow_succ,mul_assoc]
theorem base_right (k g : ℕ) : 2^k*(2*g+1) = base k g+2^k := by rw [mul_add,mul_one,base_left]

variable {x y : Row} {g : ℕ}

theorem run_ct (hl : d+k=15) (hx : ∀ i < 2^k, x (2^k*g+i) = y i) (hs : i < 2^k) :
    runCT m k x (2^k*g+i) = ct m k d g y i := by
  induction k generalizing i x y d g with
  | zero => exact hx _ hs
  | succ k ih =>
    have hd : 14-k = d := by omega
    have hb (j) (hj : j < 2^k) := layer_pair (m := m) x false g hj
    have hx' (j) (hj : j < 2^k) :
        (layer m k false x (base k g+j),layer m k false x (base k g+j+2^k)) =
          halves m d g k y j := by
      rw [hb _ hj,hd,halves,add_assoc,add_comm j,base,
        hx _ (by rw [pow_succ];omega),hx _ (by rw [pow_succ];omega)]
      rfl
    rw [runCT,ct]
    dsimp only
    rw [pow_succ] at hs
    split
    · rename_i hi
      have hl' (j) (hj : j < 2^k) :
          layer m k false x (2^k*(2*g)+j) = lo m d g k y j := by
        rw [base_left]
        exact congrArg Prod.fst (hx' _ hj)
      have h := ih (d := d+1) (by omega) hl' hi
      rw [base_left] at h;exact h
    · have hr (j) (hj : j < 2^k) :
          layer m k false x (2^k*(2*g+1)+j) = PackedRing.hi m d g k y j := by
        rw [base_right,add_right_comm]
        exact congrArg Prod.snd (hx' _ hj)
      have h := ih (d := d+1) (by omega) hr (show i-2^k < 2^k by omega)
      rw [base_right,add_assoc,Nat.add_sub_of_le (by omega)] at h
      exact h

theorem run_gs (hl : d+k=15) (hx : ∀ i < 2^k, x (2^k*g+i) = y i) (hs : i < 2^k) :
    runGS m k x (2^k*g+i) = gs m k d g y i := by
  induction k generalizing i y d g with
  | zero => exact hx _ hs
  | succ k ih =>
    have hl' (j) (hj : j < 2^k) : x (2^k*(2*g)+j) = y j := by
      rw [base_left]; exact hx _ (by rw [pow_succ];omega)
    have hr (j) (hj : j < 2^k) : x (2^k*(2*g+1)+j) = (fun l => y (2^k+l)) j := by
      rw [base_right,add_assoc];exact hx _ (by rw [pow_succ];omega)
    have hm := Nat.mod_lt i (by positivity : 0 < 2^k)
    have a := ih (d := d+1) (by omega) hl' hm
    have b := ih (d := d+1) (by omega) hr hm
    rw [base_left] at a
    rw [base_right,add_right_comm] at b
    rw [runGS,show 2^(k+1)*g=base k g by rfl,layer_eq _ _ _ hs,gs]
    simp only [ite_true,show 14-k=d by omega,a,b]

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
