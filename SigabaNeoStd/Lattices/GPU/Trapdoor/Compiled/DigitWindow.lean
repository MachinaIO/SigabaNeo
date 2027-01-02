import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitLayout
import SigabaNeoStd.GPU.PTX.Block.ShiftWindow

/-! # Signed 128-bit image coefficients in Q56.208 -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plane

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {j scale k : ℕ}

def right (lo hi k : ℕ) :=
  let t := AluOp.apply (.shr 64 false) [lo,k]
  let n := ofInt 32 ((64:ℤ)-k)
  let m := AluOp.apply (.shl 64) [hi,n]
  let u := (t ||| m)%2^64
  let v := signedRight hi ((k+4294967232)%2^32)
  narrow (if bit (Cmp.gt.on 32 true k 63) = 0 then u else v)

def upCount (j : ℕ) := (2^32-208+24*j)%2^32
def downCount (j : ℕ) := (2^32+208-24*j)%2^32
def delta (scale j : ℕ) := (upCount j + scale)%2^32
def blank (scale j : ℕ) :=
  taken (bit (Cmp.lt.on 32 true (delta scale j) 4294967273))

def hot (lo hi scale j : ℕ) :=
  let left := AluOp.apply (.shl 32) [narrow lo,(scale*4294967295+downCount j)%2^32]
  if bit (Cmp.lt.on 32 true (delta scale j) 0) = 0 then right lo hi (delta scale j) else left

def get (scale : ℕ) (v : ℤ) (j : ℕ) :=
  if blank scale j then 0 else hot (ofInt 64 v) (ofInt 64 (v/2^64)) scale j

def value (s : Shape) (v : ℕ → ℤ) : Values :=
  fun i j => Planes.signedDigit j (Planes.window (v i) (208-s.scale) (24*j) 24)

theorem right_eq (v : ℤ) (hk : k ≤ 96) :
    right (ofInt 64 v) (ofInt 64 (v/2^64)) k = ofInt 32 (v/2^k) := by
  have test : bit (Cmp.gt.on 32 true k 63) = 0 ↔ k ≤ 63 := by
    have eq : Lachesis.toInt 32 k = (k:ℤ) := by unfold Lachesis.toInt; split <;> omega
    simp only [bit,Cmp.on,Cmp.test,ite_true,eq,decide_eq_true_eq]
    change (if (k:ℤ) > 63 then (1:ℕ) else 0) = 0 ↔ _
    split <;> omega
  simp only [right,test]
  split
  · rename_i low
    have hz : ofInt 32 ((64:ℤ)-k) = 64-k := by unfold ofInt; omega
    simp only [hz,AluOp.apply,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt (ofInt_lt ..),
      Nat.mod_eq_of_lt (show k < 2^32 by omega), Nat.mod_eq_of_lt (show 64-k < 2^32 by omega),
      show Nat.min k 64 = k from min_eq_left (by omega),
      show Nat.min (64-k) 64 = 64-k from min_eq_left (by omega)]
    rw [joinShift _ _ (ofInt_lt ..) (by omega),join64,narrow,Nat.mod_mod,
      Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ (2:ℕ)^64),wordSlice _ (by omega)]
  · rename_i high
    rw [show (k+4294967232)%2^32 = k-64 by omega,unshiftSign _ (by omega),
      Int.ediv_ediv_of_nonneg (by positivity),← pow_add,show 64+(k-64) = k by omega]

theorem signed_delta (hs : scale ≤ 37) (hj : j < planes) :
    Lachesis.toInt 32 (delta scale j) = 24*(j:ℤ)+scale-208 := by
  unfold Lachesis.toInt delta upCount
  unfold planes at hj
  split <;> omega

private theorem left_count (hs : scale ≤ 37) (hj : j < planes) (neg : 24*j < 208-scale) :
    (scale*4294967295+downCount j)%2^32 = 208-scale-24*j := by
  unfold downCount
  unfold planes at hj
  omega

private theorem blank_eq (hs : scale ≤ 37) (hj : j < planes) :
    blank scale j = true ↔ 24*j+24 ≤ 208-scale := by
  have cmp (a b : ℕ) (ha : Lachesis.toInt 32 a = 24*(j:ℤ)+scale-208)
      (hb : Lachesis.toInt 32 b = -23) :
      taken (bit (Cmp.lt.on 32 true a b)) = true ↔ 24*j+24 ≤ 208-scale := by
    rw [taken_bit]
    simp only [Cmp.on,ite_true,Cmp.test,ha,hb,decide_eq_true_eq]
    omega
  apply cmp _ _ (signed_delta hs hj)
  unfold Lachesis.toInt
  split <;> omega

theorem get_eq (v : ℤ) (hs : scale ≤ 37) (hj : j < planes) :
    (↑(get scale v j % 2^24 : ℕ):ℤ) = Planes.window v (208-scale) (24*j) 24 := by
  have zero := blank_eq hs hj
  have left : bit (Cmp.lt.on 32 true (delta scale j) 0) = 0 ↔ ¬24*j < 208-scale := by
    simp only [bit,Cmp.on,ite_true,Cmp.test,signed_delta hs hj,decide_eq_true_eq]
    change (if 24*(j:ℤ)+scale-208 < 0 then (1:ℕ) else 0) = 0 ↔ _
    split <;> omega
  rw [get,Planes.window]
  by_cases pad : 24*j+24 ≤ 208-scale
  · rw [ite_eq_left (zero.mpr pad),ite_eq_left pad]
    rfl
  simp only [ite_eq_right (mt zero.mp pad),ite_eq_right pad,hot,left]
  unfold planes at hj
  by_cases neg : 24*j < 208-scale
  · rw [ite_eq_right (not_not.mpr neg),ite_eq_left neg]
    have d := left_count hs hj neg
    have h : 208-scale-24*j ≤ 32 := by omega
    simp only [AluOp.apply,d,Nat.mod_eq_of_lt (show 208-scale-24*j < 2^32 by omega),
      show Nat.min (208-scale-24*j) 32 = _ from min_eq_left h,Nat.shiftLeft_eq]
    rw [narrow,Nat.mod_eq_of_lt (ofInt_lt ..),lowWord _ (by decide),
      Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^24 ∣ 2^32),Int.natCast_emod,Int.natCast_mul,cast_ofInt]
    push_cast
    rfl
  rw [ite_eq_left neg,ite_eq_right neg,show delta scale j = 24*j-(208-scale) by
        unfold delta upCount; omega,right_eq _ (by omega),lowWord _ (by decide),cast_ofInt]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init
