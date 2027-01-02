import SigabaNeoStd.Lattices.GPU.Trapdoor.Uniform
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Signed
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Recovery
import SigabaNeoStd.GPU.PTX.Block.Quotient

/-! # One centered secret shared by every public CRT limb -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open PtxSym.Block.Scalar.IntOp Lachesis Signed

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def residueOf (p : ℕ) (z : ℤ) := (z%(p:ℤ)).toNat

def centerCode (v : ℕ) :=
  let test := AluOp.apply (.setp .gt 32 false) [v,1006632960]
  AluOp.apply (.sub 32) [v,AluOp.apply .selp [2013265921,0,test]]

def adjust (p v : ℕ) :=
  let a := AluOp.apply (.shr 32 true) [v,31]
  AluOp.apply (.add 32) [AluOp.apply (.and 32) [a,p],v]

def neg (x : ℕ) := bit (Cmp.lt.on 32 true x 0)

def abs32 (x : ℕ) :=
  let v := AluOp.apply (.cvt 64 32 true) [x]
  AluOp.apply .selp [AluOp.apply (.neg 64) [v],v,neg x]

def sign32 (x p r : ℕ) :=
  if ((neg x &&& bit (Cmp.ne.on 64 true r 0))%2) = 0 then r else ofInt 64 ((p:ℤ)-r)

def Small (z : ℤ) := -(2^16:ℤ) < z ∧ z < 2^16

variable {z : ℤ} {p x : ℕ} {s : Shape}

theorem small (h : s.Valid) (tape : WordTape) (i : ℕ) : Small (centered s tape i) := by
  have := centered_range s tape i
  have := h.sampling.radius
  unfold Small
  omega

theorem residue_lt (hp : 0 < p) (z : ℤ) : residueOf p z < p := by
  have := Int.emod_lt_of_pos z (show (0:ℤ) < p by omega)
  unfold residueOf
  omega

theorem residue_small (hz : Small z) (hp : 2^16 ≤ p) :
    residueOf p z = if z < 0 then (z+p).toNat else z.toNat := by
  unfold Small at hz
  rw [residueOf]
  split
  · rw [← Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]

theorem centerCode_eq (hz : Small z) :
    centerCode (residueOf Shape.main z) = ofInt 32 z := by
  have ha : residueOf Shape.main z < 2^32 :=
    (residue_lt (by decide : 0 < Shape.main) z).trans (by decide)
  simp only [centerCode,AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt (show (1006632960:ℕ) < 2^32 by decide),
    Int.ofNat_lt,decide_eq_true_eq]
  rw [residue_small hz (by decide)]
  unfold Small at hz
  by_cases hn : z < 0
  · have gt : 1006632960 < (z+↑Shape.main).toNat := by unfold Shape.main; omega
    simp only [hn,ite_true,gt,one_ne_zero,ite_false]
    congr 1
    unfold Shape.main
    omega
  · have low : ¬1006632960 < z.toNat := by omega
    simp only [hn,ite_false,low,ite_true,Int.ofNat_zero,sub_zero,Int.toNat_of_nonneg (not_lt.mp hn)]

theorem adjust_eq (hz : Small z) (hp : 2^16 ≤ p) (hp' : p < 2^31) :
    adjust p (ofInt 32 z) = residueOf p z := by
  have lim : ofInt 32 z < 2^32 := by unfold ofInt; omega
  have down : AluOp.apply (.cvt 32 64 false) [ofInt 32 z] = ofInt 32 z := narrow_eq lim
  have eq := addSign_eq (show p < 2^32 by omega) (ofInt 32 z)
  unfold addSign at eq
  rw [down] at eq
  rw [show adjust p (ofInt 32 z) = corrected p (ofInt 32 z) from eq,
    residue_small hz hp]
  unfold Small at hz
  dsimp only [corrected]
  rw [Nat.mod_eq_of_lt lim]
  by_cases hn : z < 0
  · have eq : ofInt 32 z = (z+2^32).toNat := by unfold ofInt; omega
    rw [ite_eq_right (by omega : ¬ofInt 32 z < 2^31),ite_eq_left hn,eq]
    omega
  · have eq : ofInt 32 z = z.toNat := by unfold ofInt; omega
    rw [ite_eq_left (by omega : ofInt 32 z < 2^31),ite_eq_right hn,eq]

private theorem signed (hz : Small z) :
    toInt 32 (ofInt 32 z) = z ∧ toInt 64 (ofInt 64 z) = z := by
  unfold Small at hz
  simp only [toInt,ofInt,show 32-1=31 by decide,show 64-1=63 by decide]
  constructor <;> split <;> omega

private theorem neg_eq (hz : Small z) :
    neg (ofInt 32 z) = bit (Cmp.lt.on 64 true (ofInt 64 z) 0) := by
  simp only [neg,Cmp.on,ite_true,Cmp.test,(signed hz).1,(signed hz).2]
  rfl

theorem abs32_eq (hz : Small z) : abs32 (ofInt 32 z) = magnitude (ofInt 64 z) := by
  have lt : ofInt 64 z < 2^64 := by unfold ofInt; omega
  have cvt : AluOp.apply (.cvt 64 32 true) [ofInt 32 z] = ofInt 64 z :=
    congrArg (ofInt 64) (signed hz).1
  rw [abs32,cvt,neg_eq hz]
  generalize ofInt 64 z = a at *
  have sign : Cmp.lt.on 64 true a 0 = true ↔ 2^63 ≤ a := by
    simp only [Cmp.on,ite_true,Cmp.test,decide_eq_true_eq,toInt,Nat.mod_eq_of_lt lt]
    split_ifs <;> omega
  simp only [AluOp.apply,bit,sign,magnitude]
  by_cases h : a < 2^63
  · simp only [h,ite_true,not_le.mpr h,ite_false]
  · simp only [h,ite_false,not_lt.mp h,ite_true,one_ne_zero]
    unfold ofInt
    omega

theorem sign32_eq (hz : Small z) (hp : 0 < p) (lim : p < 2^64) :
    sign32 (ofInt 32 z) p (magnitude (ofInt 64 z)%p) = residueOf p z := by
  have lt : ofInt 64 z < 2^64 := by unfold ofInt; omega
  rw [sign32,neg_eq hz]
  exact (correctSign_eq lt hp lim).trans ((residue_eq lt hp).trans (by rw [(signed hz).2]; rfl))

theorem centerDraw (h : s.Valid) (tape : WordTape) (i : ℕ) :
    ofInt 32 ((narrow ((secret s tape i).getD s.sampling.radius):ℤ)-s.sampling.radius) =
      ofInt 32 (centered s tape i) := by
  have hr := h.sampling.radius
  have lt : (secret s tape i).getD s.sampling.radius < 2^32 :=
    (value_lt (by unfold width; omega : 0 < width s) (by unfold width; omega)).trans
      (by unfold width; omega)
  rw [narrow_eq lt]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
