import SigabaNeoStd.Lattices.Algo.NegaG
import SigabaNeoStd.Lattices.GPU.Circuit.Rns
import SigabaNeoStd.Lattices.GPU.Circuit.Result

/-! # Single-limb multiplication in the standard negacyclic ring

The GPU accumulator iterates over the left polynomial. Reversing the
arguments to the library's coefficient sum gives exactly this orientation.
-/
namespace SigabaNeo.Lattices.GPU.Rns
open Cslib PtxSym Fixed Algo Algo.NegaG

set_option maxHeartbeats 1000000

variable {N q : ℕ}

private theorem difference [NeZero q] (x y : ZMod q) :
    (x.val + q - y.val) % q = (x - y).val := by
  have hy := y.val_lt
  rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_zero]

private theorem step [NeZero q] (hq : 3 ≤ q) (hQ : 2*q ≤ 2^64)
    (a b acc : ZMod q) (wrap : Bool) :
    let m := modNormParams q
    rawMulStepWord (UInt64.ofNat q) m.pow2s m.s m.d m.v
      (UInt64.ofNat a.val) (UInt64.ofNat b.val) (UInt64.ofNat acc.val) wrap =
        UInt64.ofNat (acc + (if wrap then -(b*a) else b*a)).val := by
  dsimp only [rawMulStepWord]
  have e := mulRemWord64_eq_mod hq hQ b.val_lt a.val_lt
  dsimp only at e
  rw [e, ← ZMod.val_mul]
  cases wrap
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [add_comm acc, ZMod.val_add]
    exact modAddWord_eq hQ (b*a).val_lt acc.val_lt
  · simp only [↓reduceIte, ← sub_eq_add_neg]
    rw [← difference]
    exact modSubWord_eq hQ acc.val_lt (b*a).val_lt

private theorem prefix_sum [NeZero q] (hq : 3 ≤ q) (hQ : 2*q ≤ 2^64)
    (a b : Negacyclic (ZMod q) N) (i : Fin N) {j : ℕ} (hj : j ≤ N) :
    let m := modNormParams q
    mulAccWords N i (UInt64.ofNat q) m.pow2s m.s m.d m.v
      (Unsigned.wordAt (packResidues a.coeffs)) (Unsigned.wordAt (packResidues b.coeffs)) j =
      UInt64.ofNat (∑ t ∈ Finset.range j, negaTerm N (coefG b) (coefG a) i t).val := by
  dsimp only
  induction j with
  | zero => simp [mulAccWords]
  | succ j ih =>
    have hj' : j < N := by omega
    have hi : (if i.val < j then i.val + N - j else i.val - j) < N := by split <;> omega
    rw [mulAccWords, ih (by omega), Finset.sum_range_succ]
    unfold packResidues
    rw [read_packWords _ _ hj', read_packWords _ _ hi]
    change rawMulStepWord _ _ _ _ _ (UInt64.ofNat (coefG a j).val)
      (UInt64.ofNat (coefG b (if i.val < j then i.val + N - j else i.val - j)).val) _ _ = _
    rw [step hq hQ]
    by_cases h : i.val < j
    · simp only [negaTerm, h, decide_true, ↓reduceIte, Nat.not_le.mpr h, Nat.add_comm i.val N]
    · simp only [negaTerm, h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.le_of_not_gt h]

/-- For every modulus admitted by this profile, every output word of the
certified NAND circuit is the canonical coefficient of the ring product. -/
theorem negacyclicMul_ring (p : RnsLimbParam) (h : rnsLimbFits p)
    (a b : Negacyclic (ZMod p.q) p.N) (i : Fin p.N) :
    wordResult (negacyclicMul p h) (.cons ⟨packResidues a.coeffs⟩ (.cons ⟨packResidues b.coeffs⟩ .nil)) i =
      UInt64.ofNat ((a*b).coeffs i).val := by
  have cert := negacyclicMul_correct p h
  unfold negacyclicMulGPU binaryKernel at cert
  dsimp only at cert
  rw [binary_result cert _ _ i.isLt]
  obtain ⟨_, _, hq, hQ, hw⟩ := h
  rw [hw] at hQ
  let : NeZero p.q := ⟨by omega⟩
  rw [mul_comm a b, coeffs_mul_eq_sumG _ _ _ i.isLt]
  exact prefix_sum hq hQ a b i le_rfl

end SigabaNeo.Lattices.GPU.Rns
