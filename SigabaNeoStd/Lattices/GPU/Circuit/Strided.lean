import SigabaNeoStd.Lattices.GPU.Circuit.MatrixProduct
import SigabaNeoStd.Lattices.GPU.Circuit.Result

/-! # Modular meaning of the strided word product

For a binary selector the bias used for negative terms is a multiple of
the modulus. The bounds below justify both the unsigned accumulator and
the high-half reciprocal reduction for all lengths admitted by the ABI.
-/
namespace SigabaNeo.Lattices.GPU.WordOps
open Fixed PtxSym

set_option maxHeartbeats 1000000

private theorem accumulator (a s : Words) (M : UInt64) (x y j K : ℕ) :
    mulAcc a s M x y j K = UInt64.ofNat
      (∑ t ∈ Finset.range K, (mulTerm a M x j t).toNat * (s (y+t)).toNat) := by
  induction K with
  | zero => simp [mulAcc]
  | succ K ih =>
    rw [mulAcc, ih, Finset.sum_range_succ, UInt64.ofNat_add, UInt64.ofNat_mul,
      UInt64.ofNat_toNat, UInt64.ofNat_toNat, UInt64.add_comm]

/-- Coefficient `j` of the signed convolution of a two-limb input with
a selector row, summed up to the public term count. -/
def stridedSum (q : ℕ) (a s : Words) (x y j K : ℕ) : ZMod q :=
  ∑ t ∈ Finset.range K,
    let v : ZMod q := (a (x + 2 * wrapIdx j t)).toNat
    (if j < t then -v else v) * (s (y+t)).toNat

private theorem reduction {m r : UInt64} {x y j K : ℕ} (a s : Words)
    (hK : K ≤ 1024) (hm : 0 < m.toNat) (hM : m.toNat ≤ 2^19)
    (hl : 2^64 ≤ r.toNat*m.toNat) (hu : r.toNat*m.toNat < 2^64 + m.toNat)
    (ha : ∀ t < K, (a (x + 2 * wrapIdx j t)).toNat < m.toNat)
    (hs : ∀ t < K, (s (y+t)).toNat ≤ 1) :
    (remSmall m r (mulAcc a s (shl64 m (UInt64.ofNat 16)) x y j K)).toNat =
      (stridedSum m.toNat a s x y j K).val := by
  let M := shl64 m (UInt64.ofNat 16)
  have bias : M.toNat = m.toNat * 2^16 := by
    have e := shl_ofNat (k := m.toNat) (s := 16) (by decide) (by omega)
    rw [UInt64.ofNat_toNat] at e
    rw [show M = _ from e, toNat_ofNat_lt (by omega)]
  have term (t : ℕ) (ht : t < K) :
      (mulTerm a M x j t).toNat = if j < t then m.toNat * 2^16 -
        (a (x + 2 * wrapIdx j t)).toNat else (a (x + 2 * wrapIdx j t)).toNat := by
    have := ha t ht
    unfold mulTerm
    split
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), bias]
    · rfl
  let z := ∑ t ∈ Finset.range K, (mulTerm a M x j t).toNat * (s (y+t)).toNat
  have hz : z ≤ 2^45 := by
    calc
      z ≤ ∑ _t ∈ Finset.range K, 2^35 := by
        apply Finset.sum_le_sum
        intro t ht
        have h := Finset.mem_range.mp ht
        have := ha t h
        have bound : (mulTerm a M x j t).toNat ≤ 2^35 := by
          rw [term t h]
          split <;> omega
        exact (Nat.mul_le_mul bound (hs t h)).trans (by simp)
      _ = K * 2^35 := by simp
      _ ≤ 2^45 := by omega
  have he : z * (r.toNat*m.toNat - 2^64) < 2^64 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hz) (by omega)
  have result := remSmall_eq hm (show z < 2^64 by omega) r.toNat_lt hl he
  simp only [UInt64.ofNat_toNat] at result
  let : NeZero m.toNat := ⟨hm.ne'⟩
  rw [accumulator, result, toNat_ofNat_lt ((Nat.mod_lt _ hm).trans_le (by omega)),
    ← ZMod.val_natCast]
  apply congrArg ZMod.val
  unfold z stridedSum
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have h := Finset.mem_range.mp ht
  have := ha t h
  rw [Nat.cast_mul, term t h]
  split
  · rw [Nat.cast_sub (by omega), Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_sub]
  · rfl

/-- At each output address, the selected modulus and reciprocal implement
a signed sum in the residue ring. This includes partial selector rows. -/
theorem matrixMul_mod {n na ns : ℕ} (p : Product)
    (hn : 0 < n) (ha : 0 < na) (hs : 0 < ns) (hp : p.Valid n na ns)
    (ht : p.terms ≠ 0) (a : BitVec (64*na)) (s : BitVec (64*ns)) {k : ℕ} (hk : k < n)
    (hm : 0 < (pick k p.m0 p.m1).toNat) (hM : (pick k p.m0 p.m1).toNat ≤ 2^19)
    (hl : 2^64 ≤ (pick k p.r0 p.r1).toNat * (pick k p.m0 p.m1).toNat)
    (hu : (pick k p.r0 p.r1).toNat * (pick k p.m0 p.m1).toNat <
      2^64 + (pick k p.m0 p.m1).toNat)
    (hcoeff : ∀ t < p.terms, (Unsigned.wordAt a
      (p.shape.word k + 2 * wrapIdx (p.shape.coeff k) t)).toNat < (pick k p.m0 p.m1).toNat)
    (hbit : ∀ t < p.terms, (Unsigned.wordAt s (p.shape.bit k + t)).toNat ≤ 1) :
    (wordResult (matrixMul p hn ha hs) (.cons ⟨a⟩ (.cons ⟨s⟩ .nil)) k).toNat =
      (stridedSum (pick k p.m0 p.m1).toNat (Unsigned.wordAt a) (Unsigned.wordAt s)
        (p.shape.word k) (p.shape.bit k) (p.shape.coeff k) p.terms).val := by
  have cert := matrixMul_correct p hn ha hs hp
  unfold matrixMulGPU binaryKernel at cert
  rw [binary_result cert a s hk, ite_eq_right ht, mulWord]
  have b := hp.2.2
  rw [ite_eq_right ht] at b
  exact reduction _ _ b.1 hm hM hl hu hcoeff hbit

end SigabaNeo.Lattices.GPU.WordOps
