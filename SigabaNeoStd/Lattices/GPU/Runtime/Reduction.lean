import SigabaNeoStd.Lattices.GPU.Barrett
import SigabaNeoStd.GPU.PTX.Block.DoubleWord
import SigabaNeoStd.GPU.PTX.Block.Conditions

namespace SigabaNeo.Lattices.GPU.Runtime.Reduction
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-! For a single-word dividend the high word of the Barrett reciprocal
suffices. The correction works for unit dimensions and for modulus 2^64. -/
open DoubleWord IntOp
local notation "B" => (2^64 : ℕ)

def inverse (d : ℕ) := (B-1)/d

variable {x d : ℕ}

theorem upper (d : ℕ) : Barrett.reciprocal d / B = inverse d := by
  rw [Barrett.reciprocal,Nat.div_div_eq_div_mul,Nat.mul_comm d,← Nat.div_div_eq_div_mul]
  rfl

theorem inverse_lt (d : ℕ) : inverse d < B :=
  lt_of_le_of_lt (Nat.div_le_self ..) (by decide : B-1 < B)

def trial (x d : ℕ) := x * inverse d / B

private theorem bounds (hx : x < B) (hd : 0 < d) :
    trial x d * d ≤ x ∧ x < trial x d * d + 2*d := by
  let t := trial x d
  have le : inverse d * d ≤ B := le_trans (Nat.div_mul_le_self _ _) (by decide)
  have gt : B ≤ inverse d * d + d := by
    have h := Nat.div_add_mod (B-1) d
    have := Nat.mod_lt (B-1) hd
    rw [Nat.mul_comm] at h
    unfold inverse
    omega
  have lo : t*B ≤ x*inverse d := Nat.div_mul_le_self _ _
  have hi : x*inverse d < t*B+B := by unfold t trial; omega
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < B by decide)
    calc
      _ = t*B*d := by change t*d*B = _; ring
      _ ≤ x*inverse d*d := Nat.mul_le_mul_right _ lo
      _ ≤ x*B := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ le
  · apply Nat.lt_of_mul_lt_mul_right (a := B)
    calc
      _ ≤ x*(inverse d*d+d) := Nat.mul_le_mul_left _ gt
      _ = x*inverse d*d+x*d := by ring
      _ < (t*B+B)*d+B*d :=
        Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hi hd) (Nat.mul_lt_mul_of_pos_right hx hd)
      _ = _ := by change _ = (t*d+2*d)*B;ring

def residual (x d mu : ℕ) := minus x (low (DoubleWord.high x mu) d)

def divWord (x d mu : ℕ) :=
  plus (DoubleWord.high x mu) (IntOp.choose 1 0 (geU 64 (residual x d mu) d))

def modWord (x d mu : ℕ) :=
  let r := residual x d mu
  minus r (IntOp.choose 0 d (ltU 64 r d))

theorem residual_eq (hx : x < B) (hd : 0 < d) :
    residual x d (inverse d) = x-trial x d*d := by
  have h := (bounds hx hd).1
  rw [residual,DoubleWord.high_eq hx (inverse_lt d),low_eq]
  change minus x ((trial x d*d)%B) = _
  rw [Nat.mod_eq_of_lt (h.trans_lt hx),minus_eq _ _ (by omega)]
  unfold base
  omega

theorem div_eq (hx : x < B) (hd : 0 < d) (h : d < B) :
    divWord x d (inverse d) = x/d := by
  obtain ⟨lo,hi⟩ := bounds hx hd
  rw [divWord,residual_eq hx hd,DoubleWord.high_eq hx (inverse_lt d),
    geU_eq (by omega) h,choose_eq,plus_eq]
  change (trial x d + _) % B = _
  have small := (Nat.div_le_self x d).trans_lt hx
  split
  · rename_i hc
    simp only [decide_eq_true_eq] at hc
    rw [show x/d = trial x d + 1 from
      Nat.div_eq_of_lt_le (by rw [Nat.add_mul,one_mul];omega)
        (by rw [Nat.add_mul,Nat.add_mul,one_mul];omega)] at small ⊢
    exact Nat.mod_eq_of_lt small
  · rename_i hc
    simp only [decide_eq_true_eq] at hc
    rw [Nat.add_zero]
    rw [show x/d = trial x d from
      Nat.div_eq_of_lt_le lo (by rw [Nat.add_mul,one_mul];omega)] at small ⊢
    exact Nat.mod_eq_of_lt small

theorem mod_eq (hx : x < B) (hd : 0 < d) (h : d < B) :
    modWord x d (inverse d) = x%d := by
  obtain ⟨lo,hi⟩ := bounds hx hd
  have r : x%d = (x-trial x d*d)%d := by
    calc
      _ = (x-trial x d*d + trial x d*d)%d := congrArg (·%d) (Nat.sub_add_cancel lo).symm
      _ = _ := by simp [Nat.add_mod]
  rw [modWord,residual_eq hx hd,ltU_eq (by omega) h,choose_eq,r]
  split
  · rename_i hc
    simp only [decide_eq_true_eq] at hc
    rw [Nat.mod_eq_of_lt hc,minus_eq _ _ (by omega)]
    unfold base
    omega
  · rename_i hc
    simp only [decide_eq_true_eq] at hc
    rw [Nat.mod_eq_sub_mod (a := x-trial x d*d) (b := d) (by omega),
      Nat.mod_eq_of_lt (by omega),minus_eq _ _ (by omega)]
    unfold base
    omega

theorem reduce_eq (hx : x < B) (hd : 0 < d) (h : d ≤ B) :
    modWord x (d%B) (Barrett.reciprocal d / B) = x%d := by
  rw [upper]
  rcases h.eq_or_lt with rfl|lt
  · rw [Nat.mod_self,Nat.mod_eq_of_lt hx,modWord,IntOp.choose]
    have eq : ∀ p, AluOp.apply .selp [0,0,p] = 0 := by
      intro p
      simp [AluOp.apply]
    rw [eq, residual,low_eq,Nat.mul_zero,Nat.zero_mod,minus_eq _ _ (by omega),
      minus_eq _ _ (by omega)]
    unfold base
    omega
  · rw [Nat.mod_eq_of_lt lt,mod_eq hx hd lt]

end SigabaNeo.Lattices.GPU.Runtime.Reduction
