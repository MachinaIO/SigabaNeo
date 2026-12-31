import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionMulWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRoundWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Refine.Rounding

/-!
# Word arithmetic of the tail contraction in decision_refill_kernel

Instructions 584 to 730 multiply the eight saved tail words by the row bound `R`, shift the
product right by 36 bits and add one when a discarded bit is set. The multiplication rows
are stated for any factor given by a 32-bit low part and a small high part.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open DecisionFirst

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512

/-! ## Rows of a product by a two-part factor -/

/-- The low partial product of row `k` plus the low half of the incoming carry. -/
def rowSum (lo : UInt64) (x k : ℕ) (c : UInt64) : UInt64 :=
  lo * low32 (u (Fixed.word x k)) + (c &&& 4294967295)

/-- The carry that leaves row `k`, for a factor with low part `lo` and high part `hi`. -/
def rowCarry (lo hi : UInt64) (x : ℕ) : ℕ → UInt64
  | 0 => shrw 64 (lo * low32 (u (Fixed.word x 0))) 32 + hi * low32 (u (Fixed.word x 0))
  | k+1 => shrw 64 (rowSum lo x (k+1) (rowCarry lo hi x k)) 32 +
      shrw 64 (rowCarry lo hi x k) 32 + hi * low32 (u (Fixed.word x (k+1)))

/-- The output word of row `k`. -/
def rowOut (lo hi : UInt64) (x : ℕ) : ℕ → UInt64
  | 0 => low32 (lo * low32 (u (Fixed.word x 0)))
  | k+1 => low32 (rowSum lo x (k+1) (rowCarry lo hi x k))

/-- The exact value entering the division by `2^32` in row `k` for the factor `F`. -/
def facRow (F x k : ℕ) : ℕ := F * (x % 2^(32*(k+1))) / 2^(32*k)

variable {F A B x : ℕ} {lo hi : UInt64}

theorem facRow_succ (F x k : ℕ) :
    facRow F x (k+1) = facRow F x k / 2^32 + F * Fixed.word x (k+1) := by
  unfold facRow Fixed.word
  have b : (2:ℕ)^(32*(k+1)) = 2^(32*k) * 2^32 := by rw [← pow_add]; rfl
  rw [show 32*(k+1+1) = 32*(k+1)+32 by ring,pow_add,Nat.mod_mul,
    show F * (x % 2^(32*(k+1)) + 2^(32*(k+1)) * (x / 2^(32*(k+1)) % 2^32)) =
      F * (x % 2^(32*(k+1))) + 2^(32*(k+1)) * (F * (x / 2^(32*(k+1)) % 2^32)) by ring,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_div_eq_div_mul,← b]

theorem facRow_word (F x k : ℕ) : facRow F x k % 2^32 = Fixed.word (x * F) k := by
  unfold facRow Fixed.word
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,← pow_add,
    show 32*k+32 = 32*(k+1) by ring,Nat.mul_mod_mod,Nat.mul_comm]

theorem facRow_last (F : ℕ) (hx : x < 2^256) : facRow F x 7 / 2^32 = x * F / 2^256 := by
  unfold facRow
  rw [Nat.div_div_eq_div_mul,Nat.mod_eq_of_lt hx,Nat.mul_comm]
  norm_num

/-- Every carry is the upper part of its exact row value, and every output word the lower. -/
theorem rowCarry_nat (hl : lo.toNat = A) (hh : hi.toNat = B) (hA : A < 2^32) (hB : B ≤ 16)
    (hF : F = A + 2^32 * B) (k : ℕ) :
    (rowCarry lo hi x k).toNat = facRow F x k / 2^32 ∧
      (rowOut lo hi x k).toNat = facRow F x k % 2^32 ∧ facRow F x k / 2^32 < 2^40 := by
  subst hF
  induction k with
  | zero =>
    have w := Fixed.word_lt x 0
    have e : facRow (A + 2^32 * B) x 0 = (A + 2^32 * B) * Fixed.word x 0 := by
      unfold facRow Fixed.word
      norm_num
    have p : (A + 2^32 * B) * Fixed.word x 0 =
        A * Fixed.word x 0 + 2^32 * (B * Fixed.word x 0) := by ring
    have a : A * Fixed.word x 0 ≤ (2^32-1) * (2^32-1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have b : B * Fixed.word x 0 ≤ 16 * (2^32-1) := Nat.mul_le_mul hB (by omega)
    have t : (lo * low32 (u (Fixed.word x 0))).toNat = A * Fixed.word x 0 := by
      rw [UInt64.toNat_mul,hl,word_low]
      omega
    have h : (hi * low32 (u (Fixed.word x 0))).toNat = B * Fixed.word x 0 := by
      rw [UInt64.toNat_mul,hh,word_low]
      omega
    rw [e,p]
    generalize A * Fixed.word x 0 = U at a t
    generalize B * Fixed.word x 0 = V at b h
    refine ⟨?_,?_,by omega⟩
    · rw [rowCarry,UInt64.toNat_add,shr_nat _ _ 32 rfl (by decide),t,h]
      omega
    · rw [rowOut,low32_toNat,t]
      omega
  | succ k ih =>
    obtain ⟨c,-,lt⟩ := ih
    have w := Fixed.word_lt x (k+1)
    have p : (A + 2^32 * B) * Fixed.word x (k+1) =
        A * Fixed.word x (k+1) + 2^32 * (B * Fixed.word x (k+1)) := by ring
    have a : A * Fixed.word x (k+1) ≤ (2^32-1) * (2^32-1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have b : B * Fixed.word x (k+1) ≤ 16 * (2^32-1) := Nat.mul_le_mul hB (by omega)
    have t : (rowSum lo x (k+1) (rowCarry lo hi x k)).toNat =
        A * Fixed.word x (k+1) + facRow (A + 2^32 * B) x k / 2^32 % 2^32 := by
      rw [rowSum,UInt64.toNat_add,UInt64.toNat_mul,hl,word_low,and_nat,c]
      omega
    have h : (hi * low32 (u (Fixed.word x (k+1)))).toNat = B * Fixed.word x (k+1) := by
      rw [UInt64.toNat_mul,hh,word_low]
      omega
    rw [facRow_succ,p]
    generalize facRow (A + 2^32 * B) x k / 2^32 = C at c lt t
    generalize A * Fixed.word x (k+1) = U at a t
    generalize B * Fixed.word x (k+1) = V at b h
    refine ⟨?_,?_,by omega⟩
    · rw [rowCarry,UInt64.toNat_add,UInt64.toNat_add,shr_nat _ _ 32 rfl (by decide),
        shr_nat _ _ 32 rfl (by decide),t,h,c]
      omega
    · rw [rowOut,low32_toNat,t]
      omega

/-! ## The factor `R` read from register 512 -/

/-- The low 32 bits of the factor. -/
def tailLow (r : UInt64) : UInt64 := r &&& 4294967295

/-- The bits of the factor above the low word. -/
def tailHigh (r : UInt64) : UInt64 := shrw 64 r 32

variable {R : ℕ}

theorem tailLow_nat (hR : R ≤ 2^35) : (tailLow (u R)).toNat = R % 2^32 := by
  rw [tailLow,and_nat,toNat_ofNat_lt (by omega)]

theorem tailHigh_nat (hR : R ≤ 2^35) : (tailHigh (u R)).toNat = R / 2^32 := by
  rw [tailHigh,shr_nat _ _ 32 rfl (by decide),toNat_ofNat_lt (by omega)]

theorem tailRows (hR : R ≤ 2^35) (k : ℕ) :
    (rowCarry (tailLow (u R)) (tailHigh (u R)) x k).toNat = facRow R x k / 2^32 ∧
      (rowOut (tailLow (u R)) (tailHigh (u R)) x k).toNat = facRow R x k % 2^32 ∧
      facRow R x k / 2^32 < 2^40 :=
  rowCarry_nat (tailLow_nat hR) (tailHigh_nat hR) (Nat.mod_lt _ (by decide)) (by omega)
    (by omega) k

/-- Row `k` leaves word `k` of the product. -/
theorem rowOut_eq (hR : R ≤ 2^35) (k : ℕ) :
    rowOut (tailLow (u R)) (tailHigh (u R)) x k = u (Fixed.word (x * R) k) := by
  apply UInt64.toNat_inj.mp
  have := Fixed.word_lt (x * R) k
  rw [(tailRows hR k).2.1,facRow_word,toNat_ofNat_lt (by omega)]

/-- The last carry is the product above its eight low words. -/
theorem rowCarry_last (hR : R ≤ 2^35) (hx : x < 2^256) :
    rowCarry (tailLow (u R)) (tailHigh (u R)) x 7 = u (x * R / 2^256) := by
  apply UInt64.toNat_inj.mp
  have h := tailRows (x := x) hR 7
  rw [facRow_last R hx] at h
  rw [h.1,toNat_ofNat_lt (by omega)]

/-- The ninth product word is the low half of the last carry. -/
theorem rowTop_eq (hR : R ≤ 2^35) (hx : x < 2^256) :
    low32 (rowCarry (tailLow (u R)) (tailHigh (u R)) x 7) = u (Fixed.word (x * R) 8) := by
  apply UInt64.toNat_inj.mp
  have h := tailRows (x := x) hR 7
  have := Fixed.word_lt (x * R) 8
  rw [facRow_last R hx] at h
  rw [low32_toNat,h.1,toNat_ofNat_lt (by omega)]
  rfl

theorem product_carry (hR : R ≤ 2^35) (hx : x < 2^256) : x * R / 2^256 < 2^40 := by
  have h := tailRows (x := x) hR 7
  rw [facRow_last R hx] at h
  exact h.2.2

/-! ## The 36-bit shift -/

/-- The four top bits of a 32-bit value, in place. -/
theorem high_mask {y : ℕ} (hy : y < 2^32) : y &&& 4026531840 = y / 2^28 * 2^28 := by
  have low : (y &&& 4026531840) % 2^28 = 0 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod,Nat.and_assoc]
    exact Nat.and_zero y
  have high : (y &&& 4026531840) / 2^28 = y / 2^28 := by
    rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow]
    change y / 2^28 &&& 2^4-1 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [← Nat.div_add_mod (y &&& 4026531840) (2^28),low,high]
  omega

/-- The top output word for any 64-bit carry `c` above the eighth product word. -/
theorem crown_nat {c : ℕ} (hc : c < 2^64) :
    (crown (u c) (u (c % 2^32))).toNat = c / 16 % 2^32 := by
  have m := high_mask (Nat.mod_lt (c / 2^4) (show 0 < 2^32 by decide))
  rw [crown,low32_toNat,UInt64.toNat_or,low32_toNat,UInt64.toNat_and,low32_toNat,
    shr_nat _ _ 4 rfl (by decide),shr4,toNat_ofNat_lt hc,toNat_ofNat_lt (by omega)]
  change ((c / 2^4 % 2^32 &&& 4026531840) % 2^32 ||| c % 2^32 % 2^32 / 16) % 2^32 = _
  rw [m,Nat.mod_eq_of_lt (a := _ * 2^28) (by omega),← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega),Nat.shiftLeft_eq]
  omega

variable {p : ℕ}

/-- The top output word is word seven of the quotient by `2^36`. -/
theorem crown_top (h : p / 2^256 < 2^64) :
    crown (u (p / 2^256)) (u (Fixed.word p 8)) = u (Fixed.word (p / 2^36) 7) := by
  have e : Fixed.word p 8 = p / 2^256 % 2^32 := rfl
  apply UInt64.toNat_inj.mp
  rw [e,crown_nat h,word_nat]
  unfold Fixed.word
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  rfl

/-- The test of the discarded bits fails exactly when one of them is set. -/
theorem exact_iff (p : ℕ) :
    exact (u (Fixed.word p 0)) (u (Fixed.word p 1)) = 0 ↔ p % 2^36 ≠ 0 := by
  have h₀ := Fixed.word_lt p 0
  have h₁ := Fixed.word_lt p 1
  have a : Fixed.word p 1 &&& 15 = Fixed.word p 1 % 2^4 := Nat.and_two_pow_sub_one_eq_mod _ 4
  have z : (low32 (low32 (u (Fixed.word p 1) &&& 15) ||| u (Fixed.word p 0))).toNat % 2^32 = 0 ↔
      p % 2^36 = 0 := by
    rw [low32_toNat,UInt64.toNat_or,low32_toNat,UInt64.toNat_and,word_nat,word_nat]
    change ((Fixed.word p 1 &&& 15) % 2^32 ||| Fixed.word p 0) % 2^32 % 2^32 = 0 ↔ _
    rw [a,Nat.mod_mod,Nat.mod_eq_of_lt (a := _ ||| _) (Nat.or_lt_two_pow (by omega) h₀),
      Nat.or_eq_zero_iff]
    unfold Fixed.word at *
    norm_num
    omega
  unfold exact
  change (if _ = 0 then (1:UInt64) else 0) = 0 ↔ _
  split <;> rename_i h
  · exact ⟨fun k => absurd k (by decide),fun k => absurd (z.mp h) k⟩
  · exact ⟨fun _ k => h (z.mpr k),fun _ => rfl⟩

/-- The rounded-up quotient in terms of the test of the discarded bits. -/
theorem contract_exact (x R : ℕ)
    (h : exact (u (Fixed.word (x * R) 0)) (u (Fixed.word (x * R) 1)) ≠ 0) :
    contract x R = x * R / 2^36 := by
  have := (not_iff_not.mpr (exact_iff (x * R))).mp h
  unfold contract
  split <;> omega

theorem contract_round (x R : ℕ)
    (h : exact (u (Fixed.word (x * R) 0)) (u (Fixed.word (x * R) 1)) = 0) :
    contract x R = x * R / 2^36 + 1 := by
  have := (exact_iff (x * R)).mp h
  unfold contract
  split <;> omega

/-! ## The increment chain -/

/-- A 32-bit word plus one. -/
def next (z : UInt64) : UInt64 := low32 (z + u 1)

/-- The test that an incremented word did not wrap to zero. -/
def more (z : UInt64) : UInt64 :=
  if (next z).toNat % 2^32 = (u 0).toNat % 2^32 then 0 else 1

/-- The carry into the top word after the increment of word six. -/
def spill (z : UInt64) : UInt64 :=
  if (if (next z).toNat % 2^32 = (u 0).toNat % 2^32 then (1:UInt64) else 0) = 0 then u 0 else u 1

variable {q i j : ℕ}

theorem next_nat (q i : ℕ) : (next (u (Fixed.word q i))).toNat = (Fixed.word q i + 1) % 2^32 := by
  have := Fixed.word_lt q i
  rw [next,low32_toNat,UInt64.toNat_add,word_nat]
  change (Fixed.word q i + 1) % 2^64 % 2^32 = _
  omega

theorem more_iff (q i : ℕ) : more (u (Fixed.word q i)) = 0 ↔ Fixed.word q i = 2^32-1 := by
  have := Fixed.word_lt q i
  unfold more
  rw [next_nat]
  change (if _ = 0 then (0:UInt64) else 1) = 0 ↔ _
  split <;> rename_i h
  · exact ⟨fun _ => by omega,fun _ => rfl⟩
  · exact ⟨fun k => absurd k (by decide),fun k => by omega⟩

theorem succ_div_full {b : ℕ} (h : (q+1) % b = 0) : (q+1) / b = q / b + 1 := by
  rw [Nat.succ_div,ite_eq_left (Nat.dvd_of_mod_eq_zero h)]

theorem succ_div_stop {b : ℕ} (h : ¬(q+1) % b = 0) : (q+1) / b = q / b := by
  rw [Nat.succ_div,ite_eq_right (fun k => h (Nat.mod_eq_zero_of_dvd k)),Nat.add_zero]

/-- Every word below word `i` is full exactly when adding one clears the low `32 i` bits. -/
theorem full_iff (q i : ℕ) :
    (∀ j < i, Fixed.word q j = 2^32-1) ↔ (q+1) % 2^(32*i) = 0 := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have split : (∀ j < i+1, Fixed.word q j = 2^32-1) ↔
        (∀ j < i, Fixed.word q j = 2^32-1) ∧ Fixed.word q i = 2^32-1 :=
      ⟨fun h => ⟨fun j hj => h j (by omega),h i (by omega)⟩,fun h j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with k | rfl
        · exact h.1 j k
        · exact h.2⟩
    have pos : 0 < 2^(32*i) := by positivity
    rw [split,ih,show 32*(i+1) = 32*i+32 by ring,pow_add,Nat.mod_mul]
    unfold Fixed.word
    generalize 2^(32*i) = b at *
    by_cases z : (q+1) % b = 0
    · rw [z,succ_div_full z]
      simp only [Nat.zero_add,true_and,Nat.mul_eq_zero]
      constructor
      · intro k
        right
        omega
      · rintro (k | k) <;> omega
    · exact ⟨fun h => absurd h.1 z,fun h => absurd (Nat.add_eq_zero_iff.mp h).1 z⟩

/-- Word `i` of the successor when every lower word is full. -/
theorem word_succ_full (h : ∀ j < i, Fixed.word q j = 2^32-1) :
    Fixed.word (q+1) i = (Fixed.word q i + 1) % 2^32 := by
  unfold Fixed.word
  rw [succ_div_full ((full_iff q i).mp h)]
  omega

/-- Word `i` of the successor when a lower word absorbs the carry. -/
theorem word_succ_stop (hj : j < i) (h : Fixed.word q j ≠ 2^32-1) :
    Fixed.word (q+1) i = Fixed.word q i := by
  unfold Fixed.word
  rw [succ_div_stop fun k => h ((full_iff q i).mpr k j hj)]

/-- A full word under full lower words becomes zero. -/
theorem wrapped (h : ∀ j < i, Fixed.word q j = 2^32-1) (hi : Fixed.word q i = 2^32-1) :
    u 0 = u (Fixed.word (q+1) i) := by
  rw [word_succ_full h,hi]
  rfl

/-- The incremented word under full lower words. -/
theorem bumped (h : ∀ j < i, Fixed.word q j = 2^32-1) :
    next (u (Fixed.word q i)) = u (Fixed.word (q+1) i) := by
  apply UInt64.toNat_inj.mp
  rw [next_nat,word_nat,word_succ_full h]

/-- A word above the one that absorbs the carry is unchanged. -/
theorem passed (hj : j < i) (h : Fixed.word q j ≠ 2^32-1) :
    u (Fixed.word q i) = u (Fixed.word (q+1) i) := by
  rw [word_succ_stop hj h]

/-- The top word after the increment of word six and its carry. -/
theorem topped (h : ∀ j < 6, Fixed.word q j = 2^32-1) :
    low32 (u (Fixed.word q 7) + spill (u (Fixed.word q 6))) = u (Fixed.word (q+1) 7) := by
  have lt := Fixed.word_lt q 7
  unfold spill
  change low32 (_ + if (if _ = 0 then (1:UInt64) else 0) = 0 then u 0 else u 1) = _
  rw [next_nat]
  by_cases k : Fixed.word q 6 = 2^32-1
  · have full : ∀ j < 7, Fixed.word q j = 2^32-1 := fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with l | rfl
      · exact h j l
      · exact k
    simp only [iff_true_intro (show (Fixed.word q 6 + 1) % 2^32 % 2^32 = 0 by omega),ite_true]
    rw [ite_eq_right (by decide)]
    exact bumped full
  · have := Fixed.word_lt q 6
    simp only [iff_false_intro (show ¬(Fixed.word q 6 + 1) % 2^32 % 2^32 = 0 by omega),ite_true,
      ite_false]
    rw [← passed (show 6 < 7 by decide) k]
    apply UInt64.toNat_inj.mp
    rw [low32_toNat,UInt64.toNat_add,word_nat]
    change (Fixed.word q 7 + 0) % 2^64 % 2^32 = _
    omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
