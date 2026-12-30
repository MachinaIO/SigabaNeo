import SigabaNeoStd.Lattices.GPU.Circuit.Matrix
import SigabaNeoStd.Lattices.GPU.Circuit.RowDotProduct
import SigabaNeoStd.Lattices.GPU.Circuit.Rns
import SigabaNeoStd.Lattices.GPU.Circuit.WordOps
import SigabaNeoStd.Lattices.GPU.Circuit.Result
import SigabaNeoStd.Lattices.GPU.Run.Matrix.Modular

/-! # Arithmetic on the actual circuit ports

The machine certificates handle all bit patterns. These projections identify
the result on reduced inputs with the usual operations on natural numbers.
All hypotheses on operand values are local to the coefficient being read.
-/
namespace SigabaNeo.Lattices.GPU
open Fixed PtxSym

set_option maxHeartbeats 800000

namespace Matrix

variable (p : Parameters) (x y : BitVec (64*p.N)) {i : ℕ}

theorem matrixAdd_mod (hi : i < p.N) (hq : 2*(p.q i).toNat ≤ 2^64)
    (hx : (Unsigned.wordAt x i).toNat < (p.q i).toNat)
    (hy : (Unsigned.wordAt y i).toNat < (p.q i).toNat) :
    (wordResult (matrixAdd p) (.cons ⟨x⟩ (.cons ⟨y⟩ .nil)) i).toNat =
      ((Unsigned.wordAt x i).toNat + (Unsigned.wordAt y i).toNat) % (p.q i).toNat := by
  rw [binary_result (matrixAdd_correct p) x y hi]
  exact add_mod hq hx hy

theorem matrixSub_mod (hi : i < p.N) (hq : 2*(p.q i).toNat ≤ 2^64)
    (hx : (Unsigned.wordAt x i).toNat < (p.q i).toNat)
    (hy : (Unsigned.wordAt y i).toNat < (p.q i).toNat) :
    (wordResult (matrixSub p) (.cons ⟨x⟩ (.cons ⟨y⟩ .nil)) i).toNat =
      ((Unsigned.wordAt x i).toNat + (p.q i).toNat - (Unsigned.wordAt y i).toNat) %
        (p.q i).toNat := by
  rw [binary_result (matrixSub_correct p) x y hi]
  exact sub_mod hq hx hy

theorem matrixNegate_mod (hi : i < p.N) (hx : (Unsigned.wordAt x i).toNat < (p.q i).toNat) :
    (wordResult (matrixNegate p) (.cons ⟨x⟩ .nil) i).toNat =
      ((p.q i).toNat - (Unsigned.wordAt x i).toNat) % (p.q i).toNat := by
  rw [unary_result (matrixNegate_correct p) x hi]
  exact neg_mod hx

end Matrix

namespace Rns

theorem matrixScale_mod (p : RnsLimbParam) (h : rnsLimbFits p)
    (c : BitVec (64*1)) (x : BitVec (64*p.N)) {i : ℕ} (hi : i < p.N)
    (hc : (Unsigned.wordAt c 0).toNat < p.q) (hx : (Unsigned.wordAt x i).toNat < p.q) :
    (wordResult (matrixScale p h) (.cons ⟨c⟩ (.cons ⟨x⟩ .nil)) i).toNat =
      (Unsigned.wordAt x i).toNat * (Unsigned.wordAt c 0).toNat % p.q := by
  have cert := matrixScale_correct p h
  unfold matrixScaleGPU at cert
  dsimp only at cert
  rw [binary_result cert c x hi]
  have hq : 2*p.q ≤ 2^64 := h.2.2.2.2 ▸ h.2.2.2.1
  have e := mulRemWord64_eq_mod h.2.2.1 hq hx hc
  simp only [UInt64.ofNat_toNat] at e
  exact (congrArg UInt64.toNat e).trans (toNat_ofNat_lt ((Nat.mod_lt _ (by omega)).trans_le
    (by omega)))

theorem baseLift_mod (p : RnsConvParam) (h : rnsBaseLiftFits p)
    (x : BitVec (64*p.N)) {i : ℕ} (hi : i < p.N) :
    (wordResult (baseLift p h) (.cons ⟨x⟩ .nil) i).toNat =
      (Unsigned.wordAt x i).toNat % p.qDst := by
  have cert := baseLift_correct p h
  unfold baseLiftGPU unaryKernel at cert
  dsimp only at cert
  rw [unary_result cert x hi]
  obtain ⟨_, _, _, hq, _, hQ, _, hw⟩ := h
  rw [hw] at hQ
  have e := remWord64_eq_mod hq hQ (Unsigned.wordAt x i)
  exact (congrArg UInt64.toNat e).trans (toNat_ofNat_lt ((Nat.mod_lt _ (by omega)).trans_le
    (by omega)))

/-- The equality case at half the source modulus belongs to the negative half. -/
theorem centeredLift_mod (p : RnsConvParam) (h : rnsCenteredLiftModFits p)
    (x : BitVec (64*p.N)) {i : ℕ} (hi : i < p.N)
    (hx : (Unsigned.wordAt x i).toNat < p.qSrc) :
    (wordResult (centeredLift p h) (.cons ⟨x⟩ .nil) i).toNat =
      let z := (Unsigned.wordAt x i).toNat
      if 2*z < p.qSrc then z else p.qDst + z - p.qSrc := by
  have cert := centeredLift_correct p h
  unfold centeredLiftGPU unaryKernel at cert
  rw [unary_result cert x hi, rawCenteredLiftWord]
  obtain ⟨_, _, _, _, hle, _, hQ, _, hw⟩ := h
  rw [hw] at hQ
  rw [UInt64.toNat_add (Unsigned.wordAt x i) (Unsigned.wordAt x i),
    Nat.mod_eq_of_lt (by omega), toNat_ofNat_lt (by omega), ← two_mul]
  dsimp only
  split
  · simp
  · rw [← UInt64.ofNat_sub hle, UInt64.toNat_add, toNat_ofNat_lt (by omega)]
    omega

end Rns

namespace Product

theorem rowDotProduct_mod (p : Shape) (table : ByteArray) (ht : table.size = 8*(49168*p.limbs))
    (x : BitVec (64*(p.digits*p.n))) (y : BitVec (64*(2*p.digits*p.n)))
    {i side : ℕ} (hi : i < p.n) (hs : side < 2)
    (hq : 2^51 ≤ (wordAt table (slot i)).toNat) (hQ : (wordAt table (slot i)).toNat < 2^57)
    (hr : (wordAt table (slot i+1)).toNat = reciprocal (wordAt table (slot i)).toNat)
    (hx : ∀ k < p.digits, (Unsigned.wordAt x (k*p.n+i)).toNat < (wordAt table (slot i)).toNat)
    (hy : ∀ k < p.digits, (Unsigned.wordAt y ((side*p.digits+k)*p.n+i)).toNat <
      (wordAt table (slot i)).toNat) :
    (wordResult (rowDotProduct p table) (.cons ⟨x⟩ (.cons ⟨y⟩ .nil)) (side*p.n+i)).toNat =
      (∑ k ∈ Finset.range p.digits, (Unsigned.wordAt x (k*p.n+i)).toNat *
        (Unsigned.wordAt y ((side*p.digits+k)*p.n+i)).toNat) % (wordAt table (slot i)).toNat := by
  have valid : side*p.n+i < 2*p.n := by interval_cases side <;> simp <;> omega
  rw [binary_result (rowDotProduct_correct p table ht) x y valid]
  exact row_dot _ _ _ hi p.digits hs hq hQ hr hx hy

end Product

namespace WordOps
variable {n c : ℕ}

/-- Rounded division by 2^16, then the selected base-four digit. -/
theorem gadgetDecompose_digit (hn : 0 < n) (h : n < 2^31)
    (x : BitVec (64*((n+7)/8))) {i : ℕ} (hi : i < n)
    (hx : (Unsigned.wordAt x (i/8)).toNat < 2^32) :
    (wordResult (gadgetDecompose hn) (.cons ⟨x⟩ .nil) i).toNat =
      ((Unsigned.wordAt x (i/8)).toNat + 32768) / 65536 / 4^(i%8) % 4 := by
  have cert := gadgetDecompose_correct hn h
  unfold gadgetDecomposeGPU unaryKernel at cert
  rw [unary_result cert x hi, dcWord]
  let a := Unsigned.wordAt x (i/8)
  have ha : a.toNat + 32768 < 2^64 := by dsimp [a]; omega
  have e : a + UInt64.ofNat 32768 = UInt64.ofNat (a.toNat + 32768) := by
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
  rw [e, shr_ofNat ha (by omega), show 3 = 2^2 - 1 by decide,
    and_low _ (by decide),
    toNat_ofNat_lt (by omega), pow_add, pow_mul, ← Nat.div_div_eq_div_mul]
  rfl

theorem modulusSwitch_round (hn : 0 < n) (h : n < 2^32)
    (x : BitVec (64*n)) {i : ℕ} (hi : i < n) (hx : (Unsigned.wordAt x i).toNat < 2^32) :
    (wordResult (modulusSwitch hn) (.cons ⟨x⟩ .nil) i).toNat =
      ((Unsigned.wordAt x i).toNat * 2048 + 2^31) / 2^32 := by
  have cert := modulusSwitch_correct hn h
  unfold modulusSwitchGPU unaryKernel at cert
  rw [unary_result cert x hi, switchWord]
  have e : Unsigned.wordAt x i = UInt64.ofNat (Unsigned.wordAt x i).toNat :=
    UInt64.ofNat_toNat.symm
  conv_lhs => rw [e]
  rw [shl_ofNat (by decide) (by omega), ← UInt64.ofNat_add,
    shr_ofNat (by omega) (by decide), toNat_ofNat_lt (by omega)]
  rfl

/-- Reversal modulo the limb modulus, preserving the constant pair. -/
theorem transpose_mod (hn : 0 < n) (h : n < 2^32) (he : n%2 = 0)
    (x : BitVec (64*n)) {i : ℕ} (hi : i < n)
    (hx : (Unsigned.wordAt x (trSrc n i)).toNat < (pick i 65537 79873).toNat) :
    (wordResult (transpose hn) (.cons ⟨x⟩ .nil) i).toNat =
      let m := (pick i 65537 79873).toNat
      let z := (Unsigned.wordAt x (trSrc n i)).toNat
      if i < 2 then z else (m-z)%m := by
  have cert := transpose_correct hn h he
  unfold transposeGPU unaryKernel at cert
  rw [unary_result cert x hi, trWord]
  split
  · rfl
  · let z := Unsigned.wordAt x (trSrc n i)
    let m := pick i 65537 79873
    refine Eq.trans ?_ (Matrix.neg_mod (q := m) (x := z) hx)
    change ((if (if z = 0 then 0 else m).toNat < z.toNat then z else
      if z = 0 then 0 else m) - z).toNat = (Matrix.neg m z).toNat
    by_cases hz : z = 0
    · simp [hz, Matrix.neg]
    · have hz' : ¬ m.toNat < z.toNat := not_lt_of_ge hx.le
      rw [ite_eq_right hz, ite_eq_right hz', Matrix.neg, ite_eq_right hz]

private theorem dotAcc_eq (a b : Words) (base c : ℕ) :
    dotAcc a b base c = UInt64.ofNat
      (∑ j ∈ Finset.range c, (a (base+j)).toNat * (b j).toNat) := by
  induction c with
  | zero => simp [dotAcc]
  | succ c ih =>
    rw [dotAcc, ih, Finset.sum_range_succ, Nat.mul_comm (a (base+c)).toNat,
      UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.ofNat_toNat, UInt64.add_comm]

theorem rowSelectSum_mod (hn : 0 < n) (hc : 0 < c) (h : n < 2^32) (h' : c < 2^32)
    (hsize : 8*(n*c) + 8*c + 8*n + 2*8 + (68*1024*1024 + 72) < 2^47)
    (x : BitVec (64*(n*c))) (y : BitVec (64*c)) {i : ℕ} (hi : i < n) :
    (wordResult (rowSelectSum hn hc) (.cons ⟨x⟩ (.cons ⟨y⟩ .nil)) i).toNat =
      (∑ j ∈ Finset.range c, (Unsigned.wordAt x (i*c+j)).toNat *
        (Unsigned.wordAt y j).toNat) % 2^32 := by
  have cert := rowSelectSum_correct hn hc h h' hsize
  unfold rowSelectSumGPU binaryKernel at cert
  rw [binary_result cert x y hi,
    selWord, dotAcc_eq, low_word, toNat_ofNat_lt (by omega)]

end WordOps
end SigabaNeo.Lattices.GPU
