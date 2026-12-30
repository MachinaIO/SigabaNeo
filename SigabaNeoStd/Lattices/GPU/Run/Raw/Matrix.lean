import SigabaNeoStd.GPU.PTX.Native.Arguments
import SigabaNeoStd.GPU.PTX.Block.Division
import SigabaNeoStd.GPU.PTX.Words

namespace SigabaNeo.Lattices.GPU.Raw
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

/-! Common limb-major matrix storage for the native kernels. The
MxxRawMatrixLimb descriptor has four u64s, two packed u32s and a u64. -/

structure Cell where
  limb : ℕ
  row : ℕ
  col : ℕ
  coeff : ℕ
  deriving DecidableEq

structure Dim where
  rows : ℕ
  cols : ℕ
  deriving DecidableEq

def Dim.polys (a : Dim) := a.rows * a.cols
def Dim.size (a : Dim) (limbs degree : ℕ) := limbs * a.polys * degree
def Dim.contains (a : Dim) (limbs degree : ℕ) (v : Cell) :=
  v.limb < limbs ∧ v.row < a.rows ∧ v.col < a.cols ∧ v.coeff < degree
def Dim.encode (a : Dim) (d : ℕ) (v : Cell) :=
  ((v.limb * a.rows + v.row) * a.cols + v.col) * d + v.coeff
def Dim.decode (a : Dim) (d i : ℕ) : Cell :=
  ⟨i/d/a.cols/a.rows,i/d/a.cols%a.rows,i/d%a.cols,i%d⟩

variable {i j d n k w : ℕ} {a : Dim} {v : Cell}

theorem div_pair (i : ℕ) (hj : j < n) : (i*n+j)/n = i := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hj,Nat.zero_add]

theorem mod_pair (i : ℕ) (hj : j < n) : (i*n+j)%n = j := by
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]

theorem pair_lt (hi : i < n) (hj : j < d) : i*d+j < n*d := by
  have := Nat.mul_le_mul_right d hi
  rw [Nat.succ_mul] at this
  omega

theorem pair_eq (i j : ℕ) : i/j*j+i%j = i := by rw [Nat.mul_comm,Nat.div_add_mod]

theorem split_lt (hi : i < n*d) : i/d < n := by
  rw [Nat.mul_comm] at hi
  exact Nat.div_lt_of_lt_mul hi

theorem Dim.decode_encode (h : a.contains n d v) : a.decode d (a.encode d v) = v := by
  rw [decode,encode,div_pair _ h.2.2.2,div_pair _ h.2.2.1,div_pair _ h.2.1,
    mod_pair _ h.2.1,mod_pair _ h.2.2.1,mod_pair _ h.2.2.2]

theorem Dim.encode_decode (a : Dim) (d i : ℕ) : a.encode d (a.decode d i) = i := by
  simp only [encode,decode,pair_eq]

theorem Dim.encode_lt (h : a.contains n d v) : a.encode d v < a.size n d := by
  rw [size,polys,← Nat.mul_assoc]
  exact pair_lt (pair_lt (pair_lt h.1 h.2.1) h.2.2.1) h.2.2.2

theorem Dim.contains_decode (hi : i < a.size n d) : a.contains n d (a.decode d i) := by
  rw [size,polys,← Nat.mul_assoc] at hi
  have hr : 0 < a.rows := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have hc : 0 < a.cols := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have h := split_lt hi
  have h' := split_lt h
  exact ⟨split_lt h',Nat.mod_lt _ hr,Nat.mod_lt _ hc,Nat.mod_lt _ hd⟩

def field (w base cols degree index : ℕ) (q : UInt64) : ℕ → UInt64
  | 0 => u base
  | 1 => u (w*cols*degree)
  | 2 => u (w*degree)
  | 3 => u w
  | 4 => u (w+2^32*index)
  | _ => q

theorem width_field (hw : w < 2^32) (i : ℕ) :
    low32 (u (w+2^32*i)) = u w := by
  rw [← UInt64.toNat_inj,low32_toNat,UInt64.toNat_ofNat',Nat.mod_mod_of_dvd _ (by decide),
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hw,toNat_ofNat_lt (by omega)]

/-- The compiler selects 32-bit division when the high halves of the
dividend and divisor are both empty. -/
theorem high {i j : ℕ} (hi : i < 2^32) (hj : j < 2^32) :
    (u i ||| u j) &&& 18446744069414584320 = 0 := by
  apply (Grid.Index.high_mask _ _).mpr
  rw [toNat_ofNat_lt (show i < 2^64 by omega),toNat_ofNat_lt (show j < 2^64 by omega)]
  exact ⟨hi,hj⟩

theorem div_word (hi : i < 2^32) (hj : j < 2^32) :
    low32 (u i / u j) = u (i/j) := by
  rw [low_div _ _ (by rw [toNat_ofNat_lt (by omega)];exact hi)]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
    toNat_ofNat_lt (by have := Nat.div_le_self i j;omega)]

theorem rem_word (i j : ℕ) : u i - u (i/j) * u j = u (i%j) := by
  rw [← UInt64.ofNat_mul,← UInt64.ofNat_sub (Nat.div_mul_le_self i j),
    ← Nat.mod_eq_sub_div_mul]

theorem linear (base off w cols d row col coeff : ℕ) :
    u (w*cols*d) * u row + u (base + w*(off*d)) + u (w*d) * u col + u w * u coeff =
      addPtr base (w*((off + row*cols + col)*d+coeff)) := by
  simp only [addPtr,← UInt64.ofNat_mul,← UInt64.ofNat_add]
  congr 1
  ring

theorem at_desc (a w z k : ℕ) :
    off (u a + u z * 48) (w+8*k) = u (a+48*z+w+8*k) := by
  change off (u a + u z * u 48) _ = _
  rw [off_eq,← UInt64.ofNat_mul,← UInt64.ofNat_add,← UInt64.ofNat_add]
  congr 1
  ring

end SigabaNeo.Lattices.GPU.Raw
