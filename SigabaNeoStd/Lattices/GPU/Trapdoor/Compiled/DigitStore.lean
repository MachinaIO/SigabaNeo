import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.LiftOffsets

/-! # Signed 24-bit stores and interleaved digit addresses -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plane

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {s : Shape} {i d j x y p : ℕ}

def mask24 (x : ℕ) := (x &&& 16777215)%2^32

def signFlag (x : ℕ) :=
  let t := AluOp.apply (.shr 32 false) [x,23]
  let a := AluOp.apply (.and 32) [t,1]
  bit (Cmp.eq.on 32 false a 1)

def digitCode (p x top : ℕ) :=
  let sign := (top &&& signFlag x)%2
  let a := mask24 x
  let v := if sign = 0 then a else (a ||| 4278190080)%2^32
  ((if sign = 0 then 0 else p) + v)%2^32

def codeIndex (n q r j : ℕ) :=
  let base := ((q*11)%2^64+extend j)%2^64
  ((base*n)%2^64+r)%2^64

theorem codeIndex_eq (h : s.Valid) (hi : i < s.cells) (hj : j < planes) :
    codeIndex s.n (i/s.n) (i%s.n) j = atIndex s i j := by
  have ht := (at_lt h hi hj).trans (ShapeFields.stride_lt h)
  have lim : j < 2^32 := by unfold planes at hj; omega
  rw [codeIndex,extend_eq lim]
  simp only [Nat.mod_add_mod,Nat.mod_mul_mod]
  rw [← Nat.mod_eq_of_lt (show atIndex s i j < 2^64 by omega)]
  rw [atIndex,cell_eq,planes]
  ring_nf

theorem signFlag_eq (x : ℕ) :
    signFlag x = if 2^23 ≤ x%2^24 then 1 else 0 := by
  have one (a : ℕ) : a &&& 1 = a%2 := by
    simp
  simp only [signFlag,AluOp.apply,Bool.false_eq_true,ite_false,one,bit,Cmp.on,Cmp.test,
    beq_iff_eq, Nat.shiftRight_eq_div_pow,show Nat.min (23%2^32) 32 = 23 by decide]
  split_ifs <;> omega

theorem mask24_eq (x : ℕ) : mask24 x = x%2^24 := by
  rw [mask24,show 16777215 = 2^24-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem digitCode_eq (hp : 2^24 ≤ p) (lim : p < 2^32)
    (top : y = if j = 10 then 1 else 0) :
    digitCode p x y = (Planes.signedDigit j (↑(x%2^24 : ℕ)) % (p:ℤ)).toNat := by
  have add : x%2^24 ||| 4278190080 = 4278190080+x%2^24 := by
    rw [Nat.lor_comm,show 4278190080 = 255 <<< 24 by decide,
      ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide : 0 < 2^24))]
  have small : (↑(x%2^24 : ℕ) : ℤ) % (p:ℤ) = ↑(x%2^24 : ℕ) := Int.emod_eq_of_lt (by omega) (by omega)
  have neg : ((↑(x%2^24 : ℕ) : ℤ)-2^24) % (p:ℤ) = (p:ℤ)+(↑(x%2^24 : ℕ)-2^24 : ℤ) := by
    rw [← Int.add_emod_right,add_comm _ (p:ℤ)]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [digitCode,signFlag_eq,mask24_eq,top]
  dsimp only [Planes.signedDigit]
  rw [add]
  have t : ((if j = 10 then 1 else 0 : ℕ) &&& if 2^23 ≤ x%2^24 then 1 else 0)%2 = 0 ↔
      ¬(j = 10 ∧ 2^23 ≤ (↑(x%2^24 : ℕ) : ℤ)) := by
    split_ifs <;> norm_num <;> omega
  simp only [t,ite_not]
  split <;> simp only [small,neg] <;> omega

theorem eq_top (x : ℕ) (hx : x < 2^32) (hy : y < 2^32) (eq : x = y ↔ j = 10) :
    bit (Cmp.eq.on 32 true x y) = if j = 10 then 1 else 0 := by
  simp only [bit,signed32 hx hy,eq]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
