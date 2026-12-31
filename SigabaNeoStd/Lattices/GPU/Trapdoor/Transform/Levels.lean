import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Adjoint

/-!
# Forward and inverse negacyclic transforms

For a full tile `raw_ntt_blocked_kernel` twists, performs ten radix-two
levels in five register passes, and writes the result in bit-reversed
order. In the inverse direction it visits the levels in the opposite
order, scales and untwists. The recursion below describes this order
on contiguous subarrays. It keeps the same lower and upper lane in
each butterfly. The indices are relative to the start of a subarray.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform

open Cslib SigabaNeo.Lattices.Trapdoor.MP12

/-- Reverse the low `k` bits of an index below `2^k`. -/
def reverseBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, j => if j < 2^k then 2 * reverseBits k j
    else 2 * reverseBits k (j - 2^k) + 1

theorem reverse_lt (k j : ℕ) : reverseBits k j < 2^k := by
  induction k generalizing j with
  | zero => simp [reverseBits]
  | succ k ih =>
    rw [reverseBits, pow_succ' 2 k]
    split
    · exact Nat.mul_lt_mul_of_pos_left (ih j) (by decide)
    · have := ih (j - 2^k)
      omega

def slot (k : ℕ) (i : Fin (2^k)) : Fin (2^k) :=
  ⟨reverseBits k i, reverse_lt k i⟩

private theorem reverse_sub (k j : ℕ) (hj : j < 2^k) :
    reverseBits k (2^k - (j+1)) = 2^k - (reverseBits k j + 1) := by
  induction k generalizing j with
  | zero => simp [reverseBits]
  | succ k ih =>
    rw [pow_succ' 2 k] at hj ⊢
    simp only [reverseBits]
    by_cases h : j < 2^k
    · rw [ite_eq_right (by omega), ite_eq_left h,
        show 2 * 2^k - (j+1) - 2^k = 2^k - (j+1) by omega, ih j h]
      have := reverse_lt k j
      omega
    · rw [ite_eq_left (by omega), ite_eq_right h,
        show 2 * 2^k - (j+1) = 2^k - (j - 2^k + 1) by omega, ih _ (by omega)]
      have := reverse_lt k (j - 2^k)
      omega

/-- The negative coefficient stride implements reversal in either order. -/
theorem slot_rev (k : ℕ) (i : Fin (2^k)) : slot k i.rev = (slot k i).rev := by
  apply Fin.ext
  simp only [slot, Fin.val_rev, reverse_sub k i i.isLt]

section Levels

variable {R : Type*} [CommRing R]

/-- Decimation in frequency. The two outputs of the top level are
the two contiguous inputs of the following level. -/
def dif : ℕ → R → (ℕ → R) → ℕ → R
  | 0, _, x, _ => x 0
  | k+1, ω, x, j =>
    if j < 2^k then dif k (ω^2) (fun i ↦ x i + x (2^k+i)) j
    else dif k (ω^2) (fun i ↦ (x i - x (2^k+i))*ω^i) (j-2^k)

/-- Decimation in time. The inverse uses the inverse twiddle table. -/
def dit : ℕ → R → (ℕ → R) → ℕ → R
  | 0, _, x, _ => x 0
  | k+1, ω, x, i =>
    let j := if i < 2^k then i else i-2^k
    let a := dit k (ω^2) x j
    let b := dit k (ω^2) (fun l ↦ x (2^k+l)) j * ω^j
    if i < 2^k then a+b else a-b

theorem dif_eval (k : ℕ) (ψ : R) (hψ : ψ^(2^k) = -1) (x : ℕ → R) (j : ℕ) :
    dif k (ψ^2) x j =
      ∑ i ∈ Finset.range (2^k), x i * ((ψ^2)^(reverseBits k j))^i := by
  induction k generalizing ψ x j with
  | zero => simp [dif]
  | succ k ih =>
    have hn : (ψ^2)^(2^k) = -1 := by rw [← pow_mul, ← pow_succ']; exact hψ
    have even (r : ℕ) : ((ψ^2)^(2*r))^(2^k) = 1 := by
      rw [pow_right_comm, hn, pow_mul]
      simp
    rw [dif, reverseBits, pow_succ' 2 k, two_mul, Finset.sum_range_add,
      ← Finset.sum_add_distrib]
    split
    · rw [ih _ hn]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add _ (2^k), even, pow_mul (ψ^2)]
      ring
    · rw [ih _ hn]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add _ (2^k), pow_succ (ψ^2) (2 * reverseBits k (j-2^k)),
        mul_pow _ _ (2^k), even, hn, pow_mul (ψ^2), mul_pow]
      ring

end Levels

section Inverse

variable {R : Type*} [Field R]

/-- Every inverse butterfly cancels its forward partner up to a factor
of two. Only the input slots read by this subarray have to agree. -/
theorem dit_dif (k : ℕ) (ω : R) (hω : ω ≠ 0) (x y : ℕ → R)
    (hy : ∀ j < 2^k, y j = dif k ω x j) (i : ℕ) (hi : i < 2^k) :
    dit k ω⁻¹ y i = (2^k : R) * x i := by
  induction k generalizing ω x y i with
  | zero =>
    have : i = 0 := by omega
    subst i
    simpa [dit, dif] using hy 0 (by decide)
  | succ k ih =>
    rw [pow_succ' 2 k] at hy hi
    have hl := ih (ω^2) (pow_ne_zero _ hω) (fun j ↦ x j + x (2^k+j)) y (by
      intro j hj
      rw [hy j (by omega), dif, ite_eq_left hj])
    have hu := ih (ω^2) (pow_ne_zero _ hω) (fun j ↦ (x j - x (2^k+j))*ω^j)
      (fun l ↦ y (2^k+l)) (by
        intro j hj
        rw [hy _ (by omega), dif, ite_eq_right (by omega), Nat.add_sub_cancel_left])
    have cancel (j : ℕ) (hj : j < 2^k) :
        dit k (ω^2)⁻¹ (fun l ↦ y (2^k+l)) j * ω⁻¹^j =
          (2^k : R) * (x j - x (2^k+j)) := by
      rw [hu j hj, inv_pow, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hω), mul_one]
    simp only [dit, inv_pow ω 2]
    by_cases h : i < 2^k
    · rw [ite_eq_left h, ite_eq_left h, hl i h, cancel i h, pow_succ (2:R)]
      ring
    · have h' : i - 2^k < 2^k := by omega
      rw [ite_eq_right h, ite_eq_right h, hl _ h', cancel _ h', Nat.add_sub_of_le (le_of_not_gt h),
        pow_succ (2:R)]
      ring

end Inverse

section Ring

variable {q : ℕ} [Fact q.Prime] {k : ℕ}

/-- Full-tile input twist and DIF levels. -/
def forward (k : ℕ) (ψ : ZMod q) (x : Negacyclic (ZMod q) (2^k)) (j : Fin (2^k)) :=
  dif k (ψ^2) (fun i ↦ ψ^i * x.coeffs (Fin.ofNat (2^k) i)) j

/-- DIT levels, explicit table constant for the inverse degree and untwist. -/
noncomputable def inverse (k : ℕ) (ψ scale : ZMod q) (v : Fin (2^k) → ZMod q) :
    Negacyclic (ZMod q) (2^k) :=
  .ofCoeffs fun i ↦ dit k (ψ⁻¹^2) (fun j ↦ v (Fin.ofNat (2^k) j)) i * scale * ψ⁻¹^i.val

theorem forward_eq (hq : q ≠ 2) (ψ : ZMod q) (hψ : ψ^(2^k) = -1)
    (x : Negacyclic (ZMod q) (2^k)) (j : Fin (2^k)) :
    forward k ψ x j = (Profile.splitOfRoot rfl hq ψ hψ).eval x (slot k j) := by
  rw [forward, dif_eval _ _ hψ, ← Fin.sum_univ_eq_sum_range, Split.eval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.ofNat_val_eq_self]
  change _ = (ψ^(2 * reverseBits k j + 1))^i.val * x.coeffs i
  rw [pow_succ ψ (2 * reverseBits k j), pow_mul, mul_pow]
  ring

theorem inverse_forward (ψ scale : ZMod q) (hψ : ψ^(2^k) = -1)
    (hs : (2^k : ZMod q)*scale = 1) (x : Negacyclic (ZMod q) (2^k)) :
    inverse k ψ scale (forward k ψ x) = x := by
  have hn : ψ ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.two_pow_pos k).ne'] at hψ
    exact neg_ne_zero.mpr one_ne_zero hψ.symm
  apply Negacyclic.coeffs_injective
  funext i
  let z (j : ℕ) := ψ^j * x.coeffs (Fin.ofNat (2^k) j)
  have he : ∀ j < 2^k, forward k ψ x (Fin.ofNat (2^k) j) = dif k (ψ^2) z j := by
    intro j hj
    exact congrArg (dif k (ψ^2) z) (Nat.mod_eq_of_lt hj)
  change dit k (ψ⁻¹^2) _ i * scale * ψ⁻¹^i.val = x.coeffs i
  rw [inv_pow, dit_dif _ _ (pow_ne_zero _ hn) _ _ he _ i.isLt, inv_pow]
  simp only [z, Fin.ofNat_val_eq_self]
  calc
    _ = ((2^k : ZMod q) * scale) * (ψ^i.val * (ψ^i.val)⁻¹) * x.coeffs i := by ring
    _ = _ := by rw [hs, mul_inv_cancel₀ (pow_ne_zero _ hn), one_mul, one_mul]

theorem forward_mul (hq : q ≠ 2) (ψ : ZMod q) (hψ : ψ^(2^k) = -1)
    (x y : Negacyclic (ZMod q) (2^k)) (j : Fin (2^k)) :
    forward k ψ (x*y) j = forward k ψ x j * forward k ψ y j := by
  simp only [forward_eq hq ψ hψ, Split.eval_mul]

/-- Pointwise multiplication between the two transforms yields the
product modulo `X^(2^k)+1` for the polynomial type of the sampler. -/
theorem multiply (hq : q ≠ 2) (ψ scale : ZMod q) (hψ : ψ^(2^k) = -1)
    (hs : (2^k : ZMod q)*scale = 1) (x y : Negacyclic (ZMod q) (2^k)) :
    inverse k ψ scale (fun j ↦ forward k ψ x j * forward k ψ y j) = x*y := by
  simp only [← forward_mul hq ψ hψ]
  exact inverse_forward ψ scale hψ hs _

/-- Both slots of each conjugate pair occur in reversed order in memory,
since bit reversal commutes with complementing every index bit. -/
theorem forward_conjugate (hq : q ≠ 2) (ψ : ZMod q) (hψ : ψ^(2^k) = -1)
    (x : Negacyclic (ZMod q) (2^k)) (j : Fin (2^k)) :
    forward k ψ (conjugate x) j = forward k ψ x j.rev := by
  rw [forward_eq hq ψ hψ, forward_eq hq ψ hψ, slot_rev]
  exact eval_conjugate_splitOfRoot rfl hq ψ hψ x _

theorem forward_sum {ι : Type*} [Fintype ι] (hq : q ≠ 2) (ψ : ZMod q) (hψ : ψ^(2^k) = -1)
    (x : ι → Negacyclic (ZMod q) (2^k)) (j : Fin (2^k)) :
    forward k ψ (∑ i, x i) j = ∑ i, forward k ψ (x i) j := by
  simp only [forward_eq hq ψ hψ, Split.eval_sum]

theorem forward_add (hq : q ≠ 2) (ψ : ZMod q) (hψ : ψ^(2^k) = -1)
    (x y : Negacyclic (ZMod q) (2^k)) (j : Fin (2^k)) :
    forward k ψ (x+y) j = forward k ψ x j + forward k ψ y j := by
  simp only [forward_eq hq ψ hψ, Split.eval, Negacyclic.coeffs_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem forward_sub (hq : q ≠ 2) (ψ : ZMod q) (hψ : ψ^(2^k) = -1)
    (x y : Negacyclic (ZMod q) (2^k)) (j : Fin (2^k)) :
    forward k ψ (x-y) j = forward k ψ x j - forward k ψ y j := by
  simp only [forward_eq hq ψ hψ, Split.eval, Negacyclic.coeffs_sub, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

theorem forward_nat (hq : q ≠ 2) (ψ : ZMod q) (hψ : ψ^(2^k) = -1)
    (a : ℕ) (j : Fin (2^k)) : forward k ψ a j = (a : ZMod q) := by
  rw [forward_eq hq ψ hψ, Split.eval, Finset.sum_eq_single (0 : Fin (2^k))]
  · simp
  · intro i _ hi
    have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [this]
  · simp

end Ring

end SigabaNeo.Lattices.GPU.Trapdoor.Transform
