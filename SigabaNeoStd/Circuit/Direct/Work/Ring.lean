import SigabaNeoStd.Circuit.Direct.Work.Arithmetic
import SigabaNeoStd.Circuit.Direct.Ring

/-!
# NAND counts for the ring library

The same arithmetic formulas can be instantiated with naturals or symbolic sizes.
A separate predecessor argument keeps all coefficients nonnegative, including the
short initial cell of the ripple adder.
-/

namespace SigabaNeo.Circuit.Direct

namespace Cost
variable {α : Type} [Add α] [Mul α] [∀ n : ℕ, OfNat α n]

def canon (k : α) := 4*k + 1
def plus (k : α) := 23*k + 10
def minus (pred : α) := 21*pred + 18
def signed (k pred : α) := minus pred + k*4
def conv (n k : α) := n * (n * (22*k*k + 67*k + 17))
def dot (m n k : α) := m * (conv n k + n * plus k)
def matMulT (m d p n k : α) := m*p * dot d n k
def vecMat (m d n k : α) := d * dot m n k
def scaleG (m n k : α) := m*2 * conv n k
def ringAdd (n k : α) := n * (2 * canon k + plus k)
def ringSub (n k pred : α) := n * (2 * canon k + minus pred)
def monomial (n k pred e : α) := e * (n * signed k pred + n*k*4)
def aut (m n k pred : α) := m*n * (n * (canon k + signed k pred + k*2 + plus k))
def magnitude (k pred : α) := canon k + signed k pred
def decode (k pred : α) := magnitude k pred + (10*k + 1) + 1
def inBox (n k pred : α) := n * decode k pred + n*2
def remainder (b k : α) := b * (14 * (k+1))
def flood (n k b : α) := n * remainder b k
def box (n k pred b : α) := n * (remainder b k + minus pred)
def cbd (n k pred e pop w : α) :=
  let count := e * pop + remainder w k
  n * (count + count + minus pred)
def lut (n k pred w e : α) :=
  w * (remainder e k + monomial n k pred e + n*k*4) +
    w*n * (w * (signed k pred + plus k))

end Cost

namespace Block

theorem canon_work (k : ℕ) : (canon k).work = Cost.canon k := by
  rw [canon, seq_work, pair_work, inv_work, all_work, wire_work, mask_work, Cost.canon]
  omega

theorem plusQ_work {k : ℕ} (hk : 0 < k) : (plusQ k).work = Cost.plus k := by
  simp only [plusQ, modular, addMod, seq_work, pair_work, wire_work, wires_work,
    add_work, ite_eq_right hk.ne', correct_work, Cost.plus]
  omega

theorem minusQ_work {k : ℕ} (hk : 0 < k) : (minusQ k).work = Cost.minus (k-1) := by
  simp only [minusQ, modular, subMod, bind_work, seq_work, pair_work, wire_work, wires_work,
    sub_work, inv_work, mask_work, add_work, ite_eq_right hk.ne', Cost.minus]
  omega

theorem signedQ_work {k : ℕ} (hk : 0 < k) : (signedQ k).work = Cost.signed k (k-1) := by
  simp only [signedQ, negateQ, seq_work, pair_work, wire_work, binary_work, constant_work,
    minusQ_work hk, mux_work, Nat.zero_add, Nat.add_zero, Cost.signed]

theorem convolution_work (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (convolution n k).work = Cost.conv n k := by
  simp only [convolution, timesQ, batch_work, fold_work, constant_work, binary_work,
    seq_work, pair_work, wire_work, mul_work, add_work, ite_eq_right (Nat.mul_pos (by decide : 0 < 2) hk).ne',
    plusQ_work hk, signedQ_work hk, Cost.conv, Cost.plus, Cost.signed, Cost.minus]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega, show d.succ - 1 = d by omega, Nat.succ_eq_add_one]
  ring

theorem ringDot_work (m n : ℕ) {k : ℕ} (hk : 0 < k) :
    (ringDot m n k).work = Cost.dot m n k := by
  simp only [ringDot, fold_work, constant_work, seq_work, pair_work, wire_work, batch_work,
    convolution_work n hk, plusQ_work hk, Nat.zero_add, Cost.dot]

theorem matMulT_work (m d p n : ℕ) {k : ℕ} (hk : 0 < k) :
    (matMulT m d p n k).work = Cost.matMulT m d p n k := by
  simp only [matMulT, batch_work, ringDot_work _ _ hk, Cost.matMulT]

theorem vecMat_work (m d n : ℕ) {k : ℕ} (hk : 0 < k) :
    (vecMat m d n k).work = Cost.vecMat m d n k := by
  simp only [vecMat, batch_work, ringDot_work _ _ hk, Cost.vecMat]

theorem scaleG_work (m n : ℕ) {k : ℕ} (hk : 0 < k) :
    (scaleG m n k).work = Cost.scaleG m n k := by
  simp only [scaleG, seq_work, batch_work, convolution_work n hk, wires_work, Nat.add_zero, Cost.scaleG]

theorem ringAdd_work (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (ringAdd n k false).work = Cost.ringAdd n k := by
  simp [ringAdd, seq_work, batch_work, canon_work, plusQ_work hk, Cost.ringAdd]

theorem ringSub_work (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (ringAdd n k true).work = Cost.ringSub n k (k-1) := by
  simp [ringAdd, seq_work, batch_work, canon_work, minusQ_work hk, Cost.ringSub]

theorem digits_work (m n k : ℕ) (tr : Bool) :
    (digits m n k tr).work = (if tr then 2*m else m)*n * Cost.canon k := by
  simp only [digits, seq_work, batch_work, canon_work, wires_work, Nat.add_zero]

theorem monomial_work (n : ℕ) {k : ℕ} (hk : 0 < k) (m e : ℕ) :
    (monomial n k m e).work = Cost.monomial n k (k-1) e := by
  induction e with
  | zero => simp only [monomial, constant_work, Cost.monomial, zero_mul]
  | succ e ih =>
    simp only [monomial, bind_work, ih, seq_work, pair_work, wire_work, rotate,
      batch_work, signedQ_work hk, mux_work, Nat.zero_add, Nat.add_zero, Cost.monomial, Nat.succ_mul]

theorem automorphism_work (m n : ℕ) {k : ℕ} (hk : 0 < k) (w j neg : ℕ) :
    (automorphism m n k w j neg).work = Cost.aut m n k (k-1) := by
  simp only [automorphism, batch_work, fold_work, constant_work, binary_work, wire_work,
    seq_work, pair_work, canon_work, signedQ_work hk, mask_work, plusQ_work hk,
    Nat.zero_add, Cost.aut]

theorem magnitude_work {k : ℕ} (hk : 0 < k) :
    (magnitude k).work = Cost.magnitude k (k-1) := by
  simp only [magnitude, seq_work, pair_work, canon_work, wire_work, signedQ_work hk,
    Nat.zero_add, Cost.magnitude]

theorem decode_work {k : ℕ} (hk : 0 < k) : (decode k).work = Cost.decode k (k-1) := by
  simp only [decode, ite_eq_right hk.ne', inv_work, binary_work, lt_work, magnitude_work hk,
    wires_work, Nat.add_zero, Cost.decode]

theorem inBox_work (n : ℕ) {k b : ℕ} (hk : 0 < k) (hb : b ≤ k) (c : ℕ) :
    (inBox n k b c).work = Cost.inBox n k (k-1) := by
  simp only [inBox, ite_eq_right (show ¬(b-1 > k ∧ c < b-1) by omega), seq_work, batch_work,
    inv_work, binary_work, wires_work, magnitude_work hk, lt_work, all_work,
    Nat.zero_add, Cost.inBox, Cost.decode]

theorem sampleU_work (n k : ℕ) : (sampleU n k).work = n * Cost.canon k := by
  simp only [sampleU, reverseWords, seq_work, wires_work, batch_work, canon_work, Nat.zero_add]

theorem sampleFlood_work (n k b : ℕ) : (sampleWide n k b false).work = Cost.flood n k b := by
  simp [sampleWide, batch_work, seq_work, pair_work, reverseWords, wires_work, rem_work,
    Cost.flood, Cost.remainder]

theorem sampleBox_work (n : ℕ) {k : ℕ} (hk : 0 < k) (b : ℕ) :
    (sampleWide n k b true).work = Cost.box n k (k-1) b := by
  simp [sampleWide, batch_work, seq_work, pair_work, reverseWords, wires_work, rem_work,
    binary_work, minusQ_work hk, Cost.box, Cost.remainder]

theorem sampleCBD_work (n : ℕ) {k : ℕ} (hk : 0 < k) (e : ℕ) :
    (sampleCBD n k e).work = Cost.cbd n k (k-1) e (5 + e.log2 * 9) (e.log2+1) := by
  simp only [sampleCBD, popcount, fold_work, constant_work, add_work, Nat.succ_ne_zero,
    ite_false, Nat.add_sub_cancel, seq_work, pair_work, wires_work, rem_work, wire_work,
    binary_work, minusQ_work hk, batch_work, Nat.zero_add, Nat.add_zero, Cost.cbd, Cost.remainder]

theorem lutCoefs_work (n : ℕ) {k : ℕ} (hk : 0 < k) (b e : ℕ) :
    (lutCoefs n k b e).work = Cost.lut n k (k-1) (2^b) e := by
  simp only [lutCoefs, lutBase, lutScalar, seq_work, batch_work, pair_work, wire_work, wires_work,
    rem_work, monomial_work n hk, mux_work, fold_work, constant_work, binary_work,
    plusQ_work hk, signedQ_work hk, Nat.zero_add, Nat.add_zero, Cost.lut, Cost.remainder]

end Block
end SigabaNeo.Circuit.Direct
