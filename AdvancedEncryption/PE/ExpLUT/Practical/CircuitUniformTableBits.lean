import PE.ExpLUT.Practical.CircuitUniformSigmaBits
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

theorem bits (a : Fits p) :
    (Tables.data p i g r m).bits ≤
      (400 + SetupNet.small p + 2*gpvWidth p) + m.size +
      5*((raw p.sigma).natAbs.size+(raw g).natAbs.size+(raw r).natAbs.size) := by
  have l : (Tables.data p i g r m).rotBits ≤ 65 :=
    Finset.sup_le fun j _ => Finset.sup_le fun t _ => Binary.small_roots a i j t
  have y : (2*m+1).size ≤ m.size+4 := by
    have := Nat.size_mul_le 2 m
    have := Nat.size_add_le (2*m) 1
    have : Nat.size 2 = 2 := by decide
    have : Nat.size 1 = 1 := by decide
    omega
  have x := coeff_bits (p := p) (g := g) (r := r) (m := m) (i := i)
  have z := scale_bits (p := p) (g := g) (r := r) (m := m) (i := i)
  have h : (Tables.data p i g r m).seedCut = m := rfl
  rw [KeyNet.Data.bits,h]
  omega

theorem sigma_ceiling (a : Fits p) : (raw p.sigma).natAbs.size ≤ p.keyCutoff.size+67 := by
  have pos : 0 < p.sigma := a.alg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have b : 13*p.sigma/2 < p.keyCutoff+1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,x⟩ := a.alg
    exact x
  have h : p.sigma*2^64 ≤ (((p.keyCutoff+1)*2^64 : ℕ) : ℚ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have v : (raw p.sigma).natAbs ≤ (p.keyCutoff+1)*2^64 := by
    have l := (Int.floor_le (p.sigma*2^64)).trans h
    have u : ⌊p.sigma*2^64⌋ ≤ ((p.keyCutoff+1)*2^64 : ℕ) := by exact_mod_cast l
    have z : 0 ≤ p.sigma*2^64 := by positivity
    simp only [raw,ite_eq_left z]
    have := Int.floor_nonneg.mpr z
    omega
  have x := Nat.size_mul_le (p.keyCutoff+1) (2^64)
  have := Nat.size_add_le p.keyCutoff 1
  have : Nat.size 1 = 1 := by decide
  have : Nat.size (2^64) = 65 := by decide
  exact (Nat.size_le_size v).trans (by omega)

def platformWidth (p : Params) :=
  400 + SetupNet.small p + 2*gpvWidth p + (24*2^48 : ℕ).size +
  5*(p.keyCutoff.size+67+(raw ((p.betaG+1 : ℚ)*trapdoorStdDev)).natAbs.size+
    (raw trapdoorStdDev).natAbs.size)

theorem profile_width (a : Fits p) (i : ℕ) : (profileData p i).bits ≤ platformWidth p := by
  apply (bits a).trans
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (sigma_ceiling a) _) _)) _

end RationalTape
end ExpLUTSaved.Uniform
