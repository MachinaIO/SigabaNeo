import SigabaNeoStd.Lattices.GPU.Buffers

/-! Reading a sequence of 64-bit draws and reading the packed random tape are the
same operation, byte for byte, including leading zeroes. -/
namespace SigabaNeo.Lattices.GPU
open Hardware Fixed PtxSym

private theorem slice_byte (x j : ℕ) :
    (x / 2^(64*(j/8)) % 2^64 / 2^(8*(j%8))) % 256 = x / 2^(8*j) % 256 := by
  change _ % 2^8 = _ % 2^8
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · have ht : k + 8*(j%8) < 64 := by omega
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hk,
      decide_eq_true ht, Bool.true_and, show k + 8*(j%8) + 64*(j/8) = k + 8*j by omega]
  · simp only [Nat.testBit_mod_two_pow, decide_eq_false hk, Bool.false_and]

theorem buffer_tape {n : ℕ} (r : BitVec (8*(8*n))) :
    buffer (n := n) (r.cast (by omega)) = tapeBytes r.toFin := by
  apply ByteArray.ext
  have hz : (buffer (n := n) (r.cast (by omega))).size = (tapeBytes r.toFin).size := by simp
  refine Array.ext hz ?_
  intro j hj hj'
  apply UInt8.toNat_inj.mp
  refine Eq.trans (congrArg UInt8.toNat
    (ofWords_get n (Unsigned.wordAt (r.cast (show 8*(8*n) = 64*n by omega))) j hj)) ?_
  have h := u64_byte_extract_toNat (Unsigned.wordAt (r.cast (show 8*(8*n) = 64*n by omega)) (j/8))
    (j%8) (by omega)
  rw [UInt8.toNat_toUInt64, Unsigned.wordAt_toNat, BitVec.toNat_cast] at h
  rw [h, slice_byte]
  have hjt : j < 8*n := by
    change j < (tapeBytes r.toFin).size at hj'
    simpa using hj'
  have ht := tapeBytes_get r.toFin j hjt
  simp only [Array.getD, hj', ↓reduceDIte] at ht
  exact ht.symm

theorem wordAt_tape {n : ℕ} (r : BitVec (8*(8*n))) (i : ℕ) :
    wordAt (tapeBytes r.toFin) i = Unsigned.wordAt r i := by
  rw [← buffer_tape r, wordAt_buffer, Unsigned.wordAt, Unsigned.blockAt, BitVec.extractLsb'_cast]
  rfl

end SigabaNeo.Lattices.GPU
