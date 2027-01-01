import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWord

/-!
# The nine words of an eight-word value times a doubled 36-bit factor

Instructions 621 to 701 of decision_first_kernel multiply the eight words of `x` by the two
32-bit halves of `2 R`. Each row adds the low partial product to the low half of the running
carry and folds the high partial product into the next carry.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512

/-- The low 32 bits of the doubled factor. -/
def mulLow (r : UInt64) : UInt64 := shl64 r 1 &&& 4294967294

/-- The bits of the doubled factor above the low word. -/
def mulHigh (r : UInt64) : UInt64 := shrw 64 r 31 &&& 4294967295

/-- The low partial product of row `k` plus the low half of the incoming carry. -/
def mulSum (r : UInt64) (x k : ℕ) (c : UInt64) : UInt64 :=
  mulLow r * low32 (u (Fixed.word x k)) + (c &&& 4294967295)

/-- The carry that leaves row `k`. -/
def mulCarry (r : UInt64) (x : ℕ) : ℕ → UInt64
  | 0 => shrw 64 (mulLow r * low32 (u (Fixed.word x 0))) 32 + mulHigh r * low32 (u (Fixed.word x 0))
  | k+1 => shrw 64 (mulSum r x (k+1) (mulCarry r x k)) 32 + shrw 64 (mulCarry r x k) 32 +
      mulHigh r * low32 (u (Fixed.word x (k+1)))

/-- The output word of row `k`. -/
def mulOut (r : UInt64) (x : ℕ) : ℕ → UInt64
  | 0 => low32 (mulLow r * low32 (u (Fixed.word x 0)))
  | k+1 => low32 (mulSum r x (k+1) (mulCarry r x k))

variable {R x : ℕ}

theorem low32_word (x k : ℕ) : low32 (u (Fixed.word x k)) = u (Fixed.word x k) := by
  apply UInt64.toNat_inj.mp
  rw [word_low,word_nat]

theorem mulLow_nat (hR : R ≤ 2^35) : (mulLow (u R)).toNat = 2 * (R % 2^31) := by
  have s : (shl64 (u R) 1).toNat = R <<< 1 := by
    rw [shl64,toNat_ofNat_lt (Nat.mod_lt _ (by decide)),toNat_ofNat_lt (by omega)]
    change R <<< 1 % 2^64 = _
    rw [Nat.shiftLeft_eq]
    omega
  rw [mulLow,UInt64.toNat_and,s]
  change R <<< 1 &&& (2^31-1) <<< 1 = _
  rw [← Nat.shiftLeft_and_distrib,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq]
  omega

theorem mulHigh_nat (hR : R ≤ 2^35) : (mulHigh (u R)).toNat = R / 2^31 := by
  rw [mulHigh,and_nat,shr_nat _ _ 31 rfl (by decide),toNat_ofNat_lt (by omega)]
  omega

/-- The exact value entering the division by `2^32` in row `k`. -/
def mulRow (R x k : ℕ) : ℕ := 2 * R * (x % 2^(32*(k+1))) / 2^(32*k)

theorem mulRow_succ (R x k : ℕ) :
    mulRow R x (k+1) = mulRow R x k / 2^32 + 2 * R * Fixed.word x (k+1) := by
  unfold mulRow Fixed.word
  have b : (2:ℕ)^(32*(k+1)) = 2^(32*k) * 2^32 := by rw [← pow_add]; rfl
  rw [show 32*(k+1+1) = 32*(k+1)+32 by ring,pow_add,Nat.mod_mul,
    show 2 * R * (x % 2^(32*(k+1)) + 2^(32*(k+1)) * (x / 2^(32*(k+1)) % 2^32)) =
      2 * R * (x % 2^(32*(k+1))) + 2^(32*(k+1)) * (2 * R * (x / 2^(32*(k+1)) % 2^32)) by ring,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_div_eq_div_mul,← b]

theorem mulRow_word (R x k : ℕ) : mulRow R x k % 2^32 = Fixed.word (x * (2 * R)) k := by
  unfold mulRow Fixed.word
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,← pow_add,
    show 32*k+32 = 32*(k+1) by ring,Nat.mul_mod_mod,Nat.mul_comm]

theorem mulRow_last (R : ℕ) (hx : x < 2^256) : mulRow R x 7 / 2^32 = x * (2 * R) / 2^256 := by
  unfold mulRow
  rw [Nat.div_div_eq_div_mul,Nat.mod_eq_of_lt hx,Nat.mul_comm]
  norm_num

/-- Every carry is the upper part of its exact row value, and every output word the lower. -/
theorem mulCarry_nat (hR : R ≤ 2^35) (k : ℕ) :
    (mulCarry (u R) x k).toNat = mulRow R x k / 2^32 ∧
      (mulOut (u R) x k).toNat = mulRow R x k % 2^32 ∧ mulRow R x k / 2^32 < 2^40 := by
  have lo := mulLow_nat hR
  have hi := mulHigh_nat hR
  induction k with
  | zero =>
    have w := Fixed.word_lt x 0
    have e : mulRow R x 0 = 2 * R * Fixed.word x 0 := by
      unfold mulRow Fixed.word
      norm_num
    have p : 2 * R * Fixed.word x 0 =
        2 * (R % 2^31) * Fixed.word x 0 + 2^32 * (R / 2^31 * Fixed.word x 0) := by
      rw [← Nat.mul_assoc,← Nat.add_mul]
      congr 1
      omega
    have a : 2 * (R % 2^31) * Fixed.word x 0 ≤ (2^32-1) * (2^32-1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have b : R / 2^31 * Fixed.word x 0 ≤ 16 * (2^32-1) := Nat.mul_le_mul (by omega) (by omega)
    have t : (mulLow (u R) * low32 (u (Fixed.word x 0))).toNat = 2 * (R % 2^31) * Fixed.word x 0 := by
      rw [UInt64.toNat_mul,lo,word_low]
      omega
    have h : (mulHigh (u R) * low32 (u (Fixed.word x 0))).toNat = R / 2^31 * Fixed.word x 0 := by
      rw [UInt64.toNat_mul,hi,word_low]
      omega
    rw [e,p]
    generalize 2 * (R % 2^31) * Fixed.word x 0 = A at a t
    generalize R / 2^31 * Fixed.word x 0 = B at b h
    refine ⟨?_,?_,by omega⟩
    · rw [mulCarry,UInt64.toNat_add,shr_nat _ _ 32 rfl (by decide),t,h]
      omega
    · rw [mulOut,low32_toNat,t]
      omega
  | succ k ih =>
    obtain ⟨c,-,lt⟩ := ih
    have w := Fixed.word_lt x (k+1)
    have p : 2 * R * Fixed.word x (k+1) =
        2 * (R % 2^31) * Fixed.word x (k+1) + 2^32 * (R / 2^31 * Fixed.word x (k+1)) := by
      rw [← Nat.mul_assoc,← Nat.add_mul]
      congr 1
      omega
    have a : 2 * (R % 2^31) * Fixed.word x (k+1) ≤ (2^32-1) * (2^32-1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have b : R / 2^31 * Fixed.word x (k+1) ≤ 16 * (2^32-1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have t : (mulSum (u R) x (k+1) (mulCarry (u R) x k)).toNat =
        2 * (R % 2^31) * Fixed.word x (k+1) + mulRow R x k / 2^32 % 2^32 := by
      rw [mulSum,UInt64.toNat_add,UInt64.toNat_mul,lo,word_low,and_nat,c]
      omega
    have h : (mulHigh (u R) * low32 (u (Fixed.word x (k+1)))).toNat =
        R / 2^31 * Fixed.word x (k+1) := by
      rw [UInt64.toNat_mul,hi,word_low]
      omega
    rw [mulRow_succ,p]
    generalize mulRow R x k / 2^32 = C at c lt t
    generalize 2 * (R % 2^31) * Fixed.word x (k+1) = A at a t
    generalize R / 2^31 * Fixed.word x (k+1) = B at b h
    refine ⟨?_,?_,by omega⟩
    · rw [mulCarry,UInt64.toNat_add,UInt64.toNat_add,shr_nat _ _ 32 rfl (by decide),
        shr_nat _ _ 32 rfl (by decide),t,h,c]
      omega
    · rw [mulOut,low32_toNat,t]
      omega

/-- Row `k` leaves word `k` of the product. -/
theorem mulOut_eq (hR : R ≤ 2^35) (k : ℕ) :
    mulOut (u R) x k = u (Fixed.word (x * (2 * R)) k) := by
  apply UInt64.toNat_inj.mp
  have := Fixed.word_lt (x * (2 * R)) k
  rw [(mulCarry_nat hR k).2.1,mulRow_word,toNat_ofNat_lt (by omega)]

/-- The last carry is the product above its eight low words. -/
theorem mulCarry_last (hR : R ≤ 2^35) (hx : x < 2^256) :
    mulCarry (u R) x 7 = u (x * (2 * R) / 2^256) := by
  apply UInt64.toNat_inj.mp
  have h := mulCarry_nat (x := x) hR 7
  rw [mulRow_last R hx] at h
  rw [h.1,toNat_ofNat_lt (by omega)]

/-- The ninth product word is the low half of the last carry. -/
theorem mulTop_eq (hR : R ≤ 2^35) (hx : x < 2^256) :
    low32 (mulCarry (u R) x 7) = u (Fixed.word (x * (2 * R)) 8) := by
  apply UInt64.toNat_inj.mp
  have h := mulCarry_nat (x := x) hR 7
  have := Fixed.word_lt (x * (2 * R)) 8
  rw [mulRow_last R hx] at h
  rw [low32_toNat,h.1,toNat_ofNat_lt (by omega)]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
