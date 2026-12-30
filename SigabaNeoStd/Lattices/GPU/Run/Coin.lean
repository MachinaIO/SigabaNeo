import SigabaNeoStd.Lattices.GPU.Run.Words

/-! Low-bit-first coin windows shared by the word and RNS samplers. -/
namespace SigabaNeo.Lattices.GPU

/-- Bit `j` of the coin buffer, low bits first. -/
def coinBit (r : ByteArray) (j : ℕ) : ℕ := (r.data.getD (j / 8) 0).toNat >>> (j % 8) &&& 1

/-- `∑_{i < m} coinBit r (b + i)`. -/
def coinSum (r : ByteArray) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => coinBit r (b + m) + coinSum r b m

theorem coinSum_le (r : ByteArray) (b m : ℕ) : coinSum r b m ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have h : coinBit r (b + m) ≤ 1 := by unfold coinBit; exact Nat.and_le_right
    unfold coinSum
    omega

end SigabaNeo.Lattices.GPU
