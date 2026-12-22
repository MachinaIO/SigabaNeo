import PE.ExpLUT.Practical.CircuitUniformScalarBits
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace RationalTape
open FixedPoint PreimageSampling FinitePE
open Tables
open ExpLUTSaved.KeyNet (gpvWidth)
open Job (ratioBits)
variable {p : Params} {i m : ℕ} {g r : ℚ}

theorem shift_bits (a : CDT.Params) : CDT.shift a ≤ a.sigma.size := by
  unfold CDT.shift
  split
  · exact Nat.zero_le _
  exact (Nat.log2_le_size _).trans (Nat.size_le_size (Nat.div_le_self _ _))

theorem noise_bits (a : Noise.Config) :
    CDT.shift (Noise.params a) ≤ (raw a.sigma).natAbs.size := by
  refine (shift_bits _).trans ?_
  change ⌊a.sigma * (BlockSampler.IntegerTable.unit : ℕ)⌋₊.size ≤ _
  rw [← Int.floor_toNat]
  exact sigma_bits a.sigma

theorem norm_bits (j : ℕ) (h : j < p.digitsPerLimb) :
    (sqrtRaw 64 (GPV.normSq p j * BlockSampler.IntegerTable.unit)).size ≤ gpvWidth p+130 := by
  have e : max (p.betaG^j).size (GPV.normSq p j).size ≤ gpvWidth p :=
    Finset.le_sup (f := fun a : Place p =>
      max (p.betaG^a.val).size (GPV.normSq p a.val).size) (Finset.mem_univ ⟨j,h⟩)
  have s : BlockSampler.IntegerTable.unit.size = 65 := by decide
  exact (sqrt_bits _).trans (by have := Nat.size_mul_le (GPV.normSq p j) BlockSampler.IntegerTable.unit; omega)

theorem digit_bits (e : GPV.Event p) :
    (Tables.digit p g e).size ≤ (raw g).natAbs.size + gpvWidth p + 195 := by
  have u := sigma_bits g
  have s : BlockSampler.IntegerTable.unit.size = 65 := by decide
  have f (a b : ℕ) := Nat.size_le_size (Nat.div_le_self a b)
  unfold Tables.digit
  dsimp only
  split
  · apply (f _ _).trans
    apply (f _ _).trans
    apply (Nat.size_mul_le _ _).trans
    have v := norm_bits (p.digitsPerLimb-1) (by have := e.2.2.isLt; omega) (p := p)
    omega
  · apply (f _ _).trans
    apply (Nat.size_mul_le _ _).trans
    apply Nat.add_le_add_right ((f _ _).trans (Nat.size_mul_le _ _)) _ |>.trans
    have v := norm_bits (e.2.2.val-1) (by have := e.2.2.isLt; omega) (p := p)
    omega

theorem scale_bits :
    (Tables.data p i g r m).scaleBits ≤
      (raw p.sigma).natAbs.size + (raw r).natAbs.size + ((raw g).natAbs.size + gpvWidth p + 195) :=
  Nat.add_le_add (Nat.add_le_add (noise_bits _) ((shift_bits _).trans (sigma_bits _)))
    (Finset.sup_le fun e _ => (shift_bits _).trans (digit_bits e))

end RationalTape
end ExpLUTSaved.Uniform
