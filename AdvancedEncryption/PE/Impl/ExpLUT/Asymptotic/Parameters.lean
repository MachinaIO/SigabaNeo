import PE.Impl.ExpLUT.Prog.Words

/-! # ExpLUT lattice dimensions along the security index

The attribute universe keeps its original 16 positions and 22-bit LUT addresses. At
index `n`, put `u = n+1`. The Mersenne bit width is linear in `u`; the ring degree is
a power of two between constant multiples of `u²`. All sampler entropy and rejection
margins scale with the same index. At `u = 1` the integers recover the original dimensions.
-/

namespace AdvancedEncryption.ExpLUT.Asymptotic

open Prog

def ringLog (n : ℕ) := 24 + 2 * (n+1).log2
def modulusBits (n : ℕ) := 65536 * (n+1)
def plainCols (n : ℕ) := 3 * (2 ^ ringLog n * modulusBits n) + 408 * (n+1)
def floodBits (n : ℕ) := 400 * (n+1)
def shiftBits (n : ℕ) := 18500 * (n+1)
def boxBits (n : ℕ) := 18750 * (n+1)
def acceptRadius (n : ℕ) := 2 ^ (boxBits n - 1) - 1 - 2 ^ shiftBits n

def dims (n : ℕ) : Dims where
  e := ringLog n
  K := modulusBits n
  b := 22
  mb := plainCols n
  hK := by unfold modulusBits; omega
  hb := by unfold modulusBits; omega
  h2 := by
    change 2 ^ 23 ∣ 2 ^ ringLog n
    exact pow_dvd_pow 2 (by unfold ringLog; omega)
  hlt := Nat.pow_lt_pow_right (by decide) (by unfold ringLog; omega)

theorem ring_degree_upper (n : ℕ) : (dims n).N ≤ 2^24 * (n+1)^2 := by
  have h := Nat.pow_log_le_self 2 (x := n+1) (by omega)
  change 2 ^ (24 + 2 * (n+1).log2) ≤ _
  rw [pow_add, Nat.mul_comm 2, pow_mul]
  rw [← Nat.log2_eq_log_two] at h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem ring_degree_lower (n : ℕ) : 2^22 * (n+1)^2 ≤ (dims n).N := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n+1)
  rw [← Nat.log2_eq_log_two, pow_succ] at h
  have h2 := Nat.pow_le_pow_left h.le 2
  change _ ≤ 2 ^ (24 + 2 * (n+1).log2)
  rw [pow_add, Nat.mul_comm 2, pow_mul]
  nlinarith only [h2]

/-- Ring coefficients, gadget digits, and each additive entropy margin grow together. -/
theorem family_sizes (n : ℕ) :
    (dims n).K = 65536 * (n+1) ∧
    (dims n).mb = 3 * ((dims n).N * (dims n).K) + 408 * (n+1) ∧
    shiftBits n + 250 * (n+1) = boxBits n ∧
    floodBits n + boxBits n + 2 < (dims n).K := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [dims, modulusBits, floodBits, boxBits, shiftBits] <;> omega

/-- The key sampler's arithmetic preconditions for the Mersenne ring. -/
theorem key_bounds (n : ℕ) :
    2 ^ boxBits n ≤ (dims n).q ∧ boxBits n ≤ (dims n).K ∧
    2 * acceptRadius n < 2 ^ boxBits n ∧
    2 ^ (boxBits n + 1) ≤ (dims n).q ∧
    2 * ((dims n).K - boxBits n) < (dims n).q := by
  have hB : 1 ≤ boxBits n := by unfold boxBits; omega
  have hk : boxBits n + 1 < (dims n).K := by change _ < modulusBits n; unfold boxBits modulusBits; omega
  have hp := Nat.pow_lt_pow_right (a := 2) (by decide) hk
  have hbq : 2 ^ (boxBits n + 1) ≤ (dims n).q := by unfold Dims.q; omega
  have hpow : 2 ^ boxBits n = 2 ^ (boxBits n - 1) * 2 := by
    conv_lhs => rw [show boxBits n = boxBits n - 1 + 1 by omega]
    rw [pow_succ]
  have hpos := Nat.two_pow_pos (boxBits n - 1)
  have hcnt (k : ℕ) : 2 * (k+2) ≤ 2 ^ (k+2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+2 = (k+2)+1 by omega, pow_succ]
      omega
  have hcnt' := hcnt ((dims n).K - 2)
  rw [Nat.sub_add_cancel (dims n).hK] at hcnt'
  refine ⟨(Nat.pow_le_pow_right (by decide) (by omega : boxBits n ≤ boxBits n+1)).trans hbq,
    by omega, ?_, hbq, ?_⟩
  · unfold acceptRadius
    rw [hpow]
    have := Nat.sub_le (2 ^ (boxBits n - 1) - 1) (2 ^ shiftBits n)
    omega
  · unfold Dims.q
    omega

end AdvancedEncryption.ExpLUT.Asymptotic
