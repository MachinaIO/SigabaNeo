import SigabaNeoStd.Lattices.GPU.Trapdoor.Refine
import SigabaNeoStd.Lattices.Trapdoor.MP12.SamplePre

/-!
# Runtime carry and signed radix planes

Each recovered value supplies one 24-bit plane. The incoming carry uses
floor division even for a negative coefficient. The runtime gap determines
how many complete planes to skip and where to join the two adjacent digits.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Planes

open Matrix
open SigabaNeo.Lattices.Trapdoor
open SigabaNeo.Lattices.Trapdoor.MP12 (Integral realM)

/-- The addend of step `j`: a recovered plane for `j < 11`, zero for every extension. -/
def input (r : ℕ → ℤ) (j : ℕ) : ℤ := if j < 11 then r j else 0

/-- The value `c` of step `j`: the incoming carry `c >> 24` plus the addend. -/
def acc (r : ℕ → ℤ) : ℕ → ℤ
  | 0 => input r 0
  | j+1 => acc r j / 2^24 + input r (j+1)

/-- `digit = uint32_t(c) & mask24`. -/
def digit (r : ℕ → ℤ) (j : ℕ) : ℤ := acc r j % 2^24

/-- The low 24 bits of the two adjacent words after shifting. -/
def word (gap : ℕ) (r : ℕ → ℤ) (k : ℕ) : ℤ :=
  let j := k+gap/24
  (digit r j / 2^(gap%24) + digit r (j+1) * 2^(24-gap%24)) % 2^24

def signedDigit (k : ℕ) (d : ℤ) : ℤ :=
  if k = 10 ∧ 2^23 ≤ d then d - 2^24 else d

def stored (gap : ℕ) (r : ℕ → ℤ) (k : ℕ) : ℤ :=
  signedDigit k (word gap r k)

def result (gap : ℕ) (r : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.range 11, stored gap r k * 2^(24*k)

/-- The integer represented by the eleven recovered planes. -/
def planeSum (r : ℕ → ℤ) : ℤ := ∑ j ∈ Finset.range 11, r j * 2^(24*j)

theorem masked_word {prev digit shift : ℕ} (hp : prev < 2^24) (hs : shift ≤ 24) :
    ((digit <<< (24-shift) % 2^32) ||| (prev >>> shift)) % 2^24 =
        (prev / 2^shift + digit * 2^(24-shift)) % 2^24 := by
  have bound : prev >>> shift < 2^(24-shift) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),
      ← pow_add,Nat.sub_add_cancel hs]
    exact hp
  rw [Nat.or_mod_two_pow,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 24 ≤ 32)),
    ← Nat.or_mod_two_pow,← Nat.shiftLeft_add_eq_or_of_lt bound, Nat.add_comm,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]

/-- Bit 23 of a 24-bit word is set exactly when the word is at least `2^23`. -/
theorem sign_bit (d : ℕ) (h : d < 2^24) : d &&& 2^23 ≠ 0 ↔ 2^23 ≤ d := by
  rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  by_cases c : d / 2^23 % 2 = 1 <;> simp only [c, decide_true, decide_false,
    Bool.toNat_true, Bool.toNat_false] <;> omega

/-- The digits and the pending carry always represent the planes consumed so far. -/
theorem carried (r : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range m, digit r j * 2^(24*j) + (acc r m - input r m) * 2^(24*m) =
      ∑ j ∈ Finset.range m, input r j * 2^(24*j) := by
  induction m with
  | zero => simp [acc]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    have e := Int.emod_add_mul_ediv (acc r m) (2^24)
    simp only [acc, digit, add_sub_cancel_right]
    rw [show 24*(m+1) = 24*m + 24 by ring, pow_add]
    linear_combination (2:ℤ)^(24*m) * e

private def remaining (r : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (11-m), r (j+m) * 2^(24*j)

private theorem remaining_succ (r : ℕ → ℤ) (m : ℕ) :
    remaining r m = input r m + remaining r (m+1)*2^24 := by
  unfold remaining input
  split
  · rename_i hm
    rw [show 11-m = 11-(m+1)+1 by omega,Finset.sum_range_succ',Finset.sum_mul]
    simp only [Nat.zero_add,Nat.mul_zero,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show j+1+m = j+(m+1) by omega,Nat.mul_succ,pow_add,mul_assoc]
  · rename_i hm
    simp [show 11-m = 0 by omega,show 11-(m+1) = 0 by omega]

private theorem expand (r : ℕ → ℤ) (m : ℕ) :
    planeSum r / 2^(24*m) = acc r m + remaining r (m+1)*2^24 := by
  induction m with
  | zero =>
    have e : planeSum r = remaining r 0 := by simp [planeSum,remaining]
    rw [e,remaining_succ]
    simp [acc]
  | succ m ih =>
    rw [Nat.mul_succ,pow_add,← Int.ediv_ediv_of_nonneg (by positivity),ih,
      Int.add_mul_ediv_right _ _ (by norm_num),remaining_succ r (m+1),acc,add_assoc (acc r m / 2^24)]

theorem digit_eq (r : ℕ → ℤ) (m : ℕ) :
    digit r m = planeSum r / 2^(24*m) % 2^24 := by
  rw [expand,Int.add_mul_emod_self_right,digit]

theorem word_eq (gap : ℕ) (r : ℕ → ℤ) (k : ℕ) :
    word gap r k = planeSum r / 2^gap / 2^(24*k) % 2^24 := by
  let j := k+gap/24
  let d := gap%24
  let v := planeSum r / 2^(24*j)
  have hd : d ≤ 24 := by unfold d; omega
  have eq : planeSum r / 2^gap / 2^(24*k) = v / 2^d := by
    unfold v j d
    rw [Int.ediv_ediv_of_nonneg (by positivity), Int.ediv_ediv_of_nonneg (by positivity),
      ← pow_add,← pow_add,show gap+24*k = 24*(k+gap/24)+gap%24 by omega]
  have low : digit r j = v % 2^24 := digit_eq ..
  have high : digit r (j+1) = v / 2^24 % 2^24 := by
    rw [digit_eq,Nat.mul_succ,pow_add,← Int.ediv_ediv_of_nonneg (by positivity)]
  have split : v / 2^d = (v%2^24) / 2^d + v/2^24 * 2^(24-d) := by
    nth_rw 1 [← Int.emod_add_mul_ediv v (2^24)]
    rw [show (2:ℤ)^24*(v/2^24) = v/2^24 * 2^(24-d) * 2^d by
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel hd,mul_comm],Int.add_mul_ediv_right _ _ (by positivity)]
  change (digit r j / 2^d + digit r (j+1)*2^(24-d)) % 2^24 = _
  rw [eq,split,low,high]
  exact (Int.ModEq.add (Int.ModEq.refl _) ((Int.mod_modEq _ _).mul_right _)).eq

theorem lower_sum (x : ℤ) (width k : ℕ) :
    ∑ j ∈ Finset.range k, x / 2^(width*j) % 2^width * 2^(width*j) =
      x % 2^(width*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, pow_add]
    simp only [Int.emod_def, ← Int.ediv_ediv_of_nonneg (by positivity : (0:ℤ) ≤ 2^(width*k))]
    ring

theorem result_eq (gap : ℕ) (r : ℕ → ℤ) (lo : -2^263 ≤ planeSum r / 2^gap)
    (hi : planeSum r / 2^gap < 2^263) : result gap r = planeSum r / 2^gap := by
  let x := planeSum r / 2^gap
  have lower : ∑ j ∈ Finset.range 10, stored gap r j * 2^(24*j) = x % 2^240 := by
    refine Eq.trans ?_ (lower_sum x 24 10)
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    simp only [x,stored,signedDigit,word_eq,ite_eq_right (by omega : ¬(j = 10 ∧
      2^23 ≤ planeSum r / 2^gap / 2^(24*j) % 2^24))]
  rw [result,Finset.sum_range_succ,lower,stored,word_eq,signedDigit]
  dsimp only [x]
  split <;> omega

/-- Planes of size at most `2^61` keep the accumulator within `2^61 + 2^38`, so neither
the `int64_t` sum nor the carry wraps. -/
theorem acc_bound (r : ℕ → ℤ) (hr : ∀ j < 11, |r j| ≤ 2^61) (j : ℕ) :
    |acc r j| ≤ 2^61 + 2^38 ∧ |acc r j / 2^24| ≤ 2^38 := by
  have hin : ∀ j, |input r j| ≤ 2^61 := fun j ↦ by
    unfold input
    split
    · exact hr j (by assumption)
    · norm_num
  have key : ∀ j, |acc r j| ≤ 2^61 + 2^38 := fun j ↦ by
    induction j with
    | zero => exact (hin 0).trans (by norm_num)
    | succ j ih =>
      have a := hin (j+1)
      rw [acc]
      rw [abs_le] at *
      omega
  have a := key j
  refine ⟨a, ?_⟩
  rw [abs_le] at *
  omega

/-! ## The step of the rounded recurrence -/

variable {m n : ℕ}

/-- Exact recoveries of the products with the digit planes of `W` sum to `K W`. -/
theorem planeSum_mulVec (K : Matrix (Fin n) (Fin n) ℤ) (a : ℕ → Fin n → ℤ) (W : Fin n → ℤ)
    (hW : ∀ l, W l = ∑ j ∈ Finset.range 11, a j l * 2^(24*j)) (i : Fin n) :
    planeSum (fun j ↦ (K *ᵥ a j) i) = (K *ᵥ W) i := by
  simp only [planeSum, mulVec, dotProduct, hW, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- One step of `floorIterates` on a vector of multiples of `2^-208` is the integer floor
of `K W / 2^gap` for the integer Gram matrix `K = XᵀX`. -/
theorem floorIterates_step (gap : ℕ) (X : Integral m n) (v : MP12.RV n) (j : ℕ) (W : Fin n → ℤ)
    (hW : ∀ l, floorIterates ((1/2^gap : ℝ) • ((realM X)ᵀ * realM X)) v (2^208) j l = W l / 2^208)
    (i : Fin n) :
    floorIterates ((1/2^gap : ℝ) • ((realM X)ᵀ * realM X)) v (2^208) (j+1) i =
      ((((Xᵀ * X) *ᵥ W) i / 2^gap : ℤ) : ℝ) / 2^208 := by
  have e : (realM X)ᵀ * realM X = (Xᵀ * X).map (Int.castRingHom ℝ) := by
    rw [realM, Matrix.map_mul, Matrix.transpose_map]
  have x : (2:ℝ)^208 * (((1/2^gap : ℝ) • ((realM X)ᵀ * realM X)) *ᵥ
      floorIterates ((1/2^gap : ℝ) • ((realM X)ᵀ * realM X)) v
      (2^208) j) i = (((Xᵀ * X) *ᵥ W) i : ℤ) / ((2^gap : ℕ) : ℝ) := by
    rw [funext hW, e]
    simp only [mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom,
      smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by field_simp
  change (⌊(2:ℝ)^208 * _⌋ : ℝ) / 2^208 = _
  rw [x, Int.floor_div_natCast, Int.floor_intCast]
  norm_num

end SigabaNeo.Lattices.GPU.Trapdoor.Planes
