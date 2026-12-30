import SigabaNeoStd.Lattices.GPU.Circuit.MatrixProduct
import SigabaNeoStd.Lattices.GPU.Circuit.Result

/-! # Zero-term mode of the word product

The masks select the active half of a twelve-row group, the matching
CRT limb and one of three powers of 64. The second half is restricted
to the constant coefficient.
-/
namespace SigabaNeo.Lattices.GPU.WordOps
open Fixed PtxSym

set_option maxHeartbeats 1000000

private theorem gate (P Q : Prop) [Decidable P] [Decidable Q] (x : UInt64)
    (hx : x.toNat % 2 = 1 ↔ Q) :
    (if P then (1 : UInt64) else 0) &&& x = if P ∧ Q then 1 else 0 := by
  by_cases h : P
  · rw [ite_eq_left h, UInt64.and_comm]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 by rfl, Nat.and_one_is_mod]
    simp only [h, true_and, ← hx]
    split <;> simp only [UInt64.toNat_one, UInt64.toNat_zero] <;> omega
  · rw [ite_eq_right h, UInt64.zero_and, ite_eq_right (by tauto)]

private theorem first_pair (k : ℕ) :
    UInt64.ofNat k &&& UInt64.ofNat 2046 = UInt64.ofNat 0 ↔ k%2048 < 2 := by
  rw [show 2046 = 2^1 * (2^10-1) by decide, and_field k (s := 1) (e := 10) (by decide), ← UInt64.toNat_inj, UInt64.toNat_ofNat',
    UInt64.toNat_ofNat']
  omega

private theorem masks {t : ℕ} (h : t < 12) :
    maskBit 63 t = (if t < 6 then 1 else 0) ∧
    maskBit 3640 t = UInt64.ofNat (t/3%2) := by
  interval_cases t <;> decide

private theorem power {t : ℕ} (h : t < 12) (P : Prop) [Decidable P] :
    (shl64 (if P then 1 else 0) (powBits t)).toNat = if P then 64^(t%3) else 0 := by
  split <;> interval_cases t <;> decide

def gadgetEntry (side : UInt64) (s : Words) (k : ℕ) : ℕ :=
  let t := k/2048%12
  if s (k/2048/12) = 1 ∧ (side = 1 ∨ k%2048 < 2) ∧
      (t < 6 ↔ side = 1) ∧ k%2 = t/3%2 then 64^(t%3) else 0

private theorem gadget_power (side : UInt64) (s : Words) (k : ℕ)
    (hside : side = 0 ∨ side = 1) (hbit : s (k/2048/12) = 0 ∨ s (k/2048/12) = 1) :
    (gadWord side s k).toNat = gadgetEntry side s k := by
  let t := k/2048%12
  have ht : t < 12 := Nat.mod_lt _ (by decide)
  obtain ⟨own,odd⟩ := masks ht
  have useBit : s (k/2048/12) = (if s (k/2048/12) = 1 then 1 else 0) := by
    rcases hbit with h|h <;> rw [h] <;> decide
  have active : (side ||| (if (if UInt64.ofNat k &&& UInt64.ofNat 2046 = UInt64.ofNat 0
      then (1 : UInt64) else 0) = 0 then UInt64.ofNat 0 else UInt64.ofNat 1)).toNat % 2 = 1 ↔
      side = 1 ∨ k%2048 < 2 := by
    simp only [first_pair]
    rcases hside with h|h <;> by_cases hc : k%2048 < 2 <;>
      simp only [h, hc, ↓reduceIte] <;> decide
  have row : (side + UInt64.ofNat 1 + maskBit 63 t).toNat % 2 = 1 ↔ (t < 6 ↔ side = 1) := by
    rw [own]
    rcases hside with h|h <;> by_cases hc : t < 6 <;>
      simp only [h, hc, ↓reduceIte] <;> decide
  have limb : (UInt64.ofNat k + UInt64.ofNat 1 + maskBit 3640 t).toNat % 2 = 1 ↔ k%2 = t/3%2 := by
    rw [odd, ← UInt64.ofNat_add, ← UInt64.ofNat_add, UInt64.toNat_ofNat']
    omega
  rw [gadWord, show 2^11 = 2048 by decide]
  conv_lhs => rw [useBit]
  rw [gate _ _ _ active, gate _ _ _ row, gate _ _ _ limb, power ht]
  simp only [gadgetEntry, and_assoc, t]

theorem matrixMul_gadget {n na ns : ℕ} (p : Product)
    (hn : 0 < n) (ha : 0 < na) (hs : 0 < ns) (hp : p.Valid n na ns)
    (ht : p.terms = 0) (a : BitVec (64*na)) (s : BitVec (64*ns)) {k : ℕ} (hk : k < n)
    (hside : Unsigned.wordAt a 0 = 0 ∨ Unsigned.wordAt a 0 = 1)
    (hbit : Unsigned.wordAt s (k/2048/12) = 0 ∨ Unsigned.wordAt s (k/2048/12) = 1) :
    (wordResult (matrixMul p hn ha hs) (.cons ⟨a⟩ (.cons ⟨s⟩ .nil)) k).toNat =
      gadgetEntry (Unsigned.wordAt a 0) (Unsigned.wordAt s) k := by
  have cert := matrixMul_correct p hn ha hs hp
  unfold matrixMulGPU binaryKernel at cert
  rw [binary_result cert a s hk, ite_eq_left ht]
  exact gadget_power _ _ _ hside hbit

end SigabaNeo.Lattices.GPU.WordOps
