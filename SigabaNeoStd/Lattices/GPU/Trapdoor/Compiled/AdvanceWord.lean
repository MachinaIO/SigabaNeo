import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitStore
import SigabaNeoStd.GPU.PTX.Block.ShiftWindow

/-! # Recovery, carry and digit recombination for a runtime gap -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Advance

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plane

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

open Recovery Planes

abbrev Source := ℕ → ℕ → Bool → ℕ

def term (f : Source) (i j : ℕ) := recover (f i j false) (f i j true)

def value (s : Shape) (f : Source) : Values := fun i => stored s.gap (term f i)

def carry (r : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => acc r j / 2^24

def low (r : ℕ → ℤ) (j : ℕ) := ofInt 24 (acc r j)

def prev (r : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | j+1 => low r j

def skip (s : Shape) := s.gap/24
def shift (s : Shape) := s.gap%24
def limit (s : Shape) := skip s+12
def target (s : Shape) (j : ℕ) := j-(skip s+1)
def index (s : Shape) (j : ℕ) := (2^32-1-skip s+j)%2^32

def merge (s : Shape) (r : ℕ → ℤ) (j : ℕ) :=
  let lo := AluOp.apply (.shr 32 false) [prev r j,shift s]
  let hi := AluOp.apply (.shl 32) [low r j,24-shift s]
  (hi ||| lo)%2^32

def skipCode (gap : ℕ) := narrow ((wide gap 2863311531%2^64) >>> 36)

variable {s : Shape} {j a b : ℕ}

theorem skip_eq (h : s.Valid) : skipCode s.gap = skip s := by
  have := h.gap_le.1
  have e : s.gap*2863311531 / 2^36 = s.gap/24 := by
    apply Nat.le_antisymm
    · apply Nat.lt_succ_iff.mp
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      omega
    · rw [Nat.le_div_iff_mul_le (by decide)]
      omega
  rw [skipCode,wide_eq (by omega) (by decide),Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show s.gap*2863311531 < 2^64 by omega),e,narrow_eq (by omega),skip]

theorem index_eq (h : s.Valid) (hj : j < limit s) (out : skip s < j) : index s j = target s j := by
  have := h.gap_le.1
  unfold index target skip
  unfold limit skip at hj
  unfold skip at out
  omega

theorem target_lt (hj : j < limit s) : target s j < planes := by
  unfold target planes
  unfold limit at hj
  omega

theorem bound (ha : a < 2^32) (b : ℕ) : |recover a b| ≤ 2^61 := by
  simp only [recover,reconstruct,Shape.main,Shape.aux,abs_le]
  split_ifs <;> omega

def crtCode (a b : ℕ) :=
  let d := AluOp.apply (.sub 32) [(a+1811939329)%2^32,b]
  let q := reduceCode Shape.aux 3416063705287649453 (wide d 9)
  let z := ((q*2013265921)%2^64+extend a)%2^64
  if bit (Cmp.gt.on 64 false z 1823957850997653504) = 0 then z else (z+14798828371714244607)%2^64

theorem crtCode_eq (ha : a < 2^32) (hb : b < 2^32) : crtCode a b = ofInt 64 (recover a b) := by
  have cvt : AluOp.apply (.cvt 32 64 false) [a] = a := narrow_eq (by omega)
  rw [← dualCode_eq ha hb,dualCode,cvt,crtCode,extend_eq ha]
  rfl

theorem acc_eq (r : ℕ → ℤ) (j : ℕ) : acc r j = input r j + carry r j := by
  cases j <;> simp [acc,carry,add_comm]

theorem step_eq (r : ℕ → ℤ) (hj : j < planes) :
    (ofInt 64 (r j)+ofInt 64 (carry r j))%2^64 = ofInt 64 (acc r j) := by
  rw [acc_eq,input,ite_eq_left hj]
  unfold ofInt
  omega

theorem low_eq (r : ℕ → ℤ) (j : ℕ) : mask24 (narrow (ofInt 64 (acc r j))) = low r j := by
  rw [mask24_eq,narrow,Nat.mod_eq_of_lt (ofInt_lt ..),lowWord _ (by decide),
    lowWord _ (by decide),low]

theorem carry_eq (r : ℕ → ℤ) (ok : ∀ k < planes, |r k| ≤ 2^61) (j : ℕ) :
    signedRight (ofInt 64 (acc r j)) 24 = ofInt 64 (carry r (j+1)) := by
  have lim := (acc_bound r ok j).1
  rw [abs_le] at lim
  have eq : Lachesis.toInt 64 (ofInt 64 (acc r j)) = acc r j := by
    generalize acc r j = z at *
    unfold Lachesis.toInt ofInt
    split <;> omega
  rw [signedRight_eq _ (by decide),eq,carry]

theorem merge_eq (s : Shape) (r : ℕ → ℤ) (out : skip s < j) :
    (↑(merge s r j % 2^24 : ℕ) : ℤ) = word s.gap r (target s j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have sh : shift s ≤ 24 := by unfold shift; omega
  have prev_lt : low r k < 2^24 := ofInt_lt ..
  have atK : target s (k+1) + s.gap/24 = k := by
    unfold target skip
    unfold skip at out
    omega
  rw [merge,prev,word]
  simp only [AluOp.apply, Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt (show shift s < 2^32 by omega),
    Nat.mod_eq_of_lt (show 24-shift s < 2^32 by omega),
    Nat.mod_eq_of_lt (show low r k < 2^32 by omega),
    show Nat.min (shift s) 32 = _ from min_eq_left (by omega),
    show Nat.min (24-shift s) 32 = _ from min_eq_left (by omega),atK]
  rw [Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^24 ∣ 2^32),masked_word prev_lt sh,
    Int.natCast_emod,Int.natCast_add,Int.natCast_ediv,Int.natCast_mul]
  simp only [low,cast_ofInt,Int.natCast_pow,shift,digit]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Advance
