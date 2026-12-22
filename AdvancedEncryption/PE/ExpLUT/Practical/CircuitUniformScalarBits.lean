import PE.ExpLUT.Practical.CircuitUniformControllerInstances

/-! Public bit estimates for every integer in the Q64 template.
They require no bound on computed constants as an extra input. -/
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

theorem div_bits (x y : ℤ) :
    (FixedPoint.div 64 x y).natAbs.size ≤ x.natAbs.size+65 := by
  rw [FixedPoint.div,Int.natAbs_tdiv]
  refine (Nat.size_le_size (Nat.div_le_self _ _)).trans ((Int.size_natAbs_mul_le _ _).trans ?_)
  exact Nat.add_le_add_left (by decide) _

theorem sqrt_bits (x : ℕ) : (sqrtRaw 64 x).size ≤ x.size+65 := by
  rw [sqrtRaw,isqrt_eq]
  refine (Nat.size_le_size (Nat.sqrt_le_self _)).trans ((Nat.size_mul_le _ _).trans ?_)
  exact Nat.add_le_add_left (by decide) _

theorem sqrtQ_bits (x : ℤ) : (sqrtQ x).natAbs.size ≤ x.natAbs.size+65 := by
  rw [sqrtQ,Int.natAbs_natCast]
  exact (sqrt_bits _).trans (Nat.add_le_add_right (Nat.size_le_size (by omega)) _)

theorem raw_bits (x : ℚ) : (raw x).natAbs.size ≤ ratioBits x+65 := by
  rw [←q64_eq]
  exact (div_bits x.num x.den).trans (by unfold ratioBits; omega)

theorem sigma_bits (x : ℚ) : (sigma x).size ≤ (raw x).natAbs.size := by
  rw [←sigma_eq,q64_eq]
  exact Nat.size_le_size (by omega)

theorem square_bits (x : ℚ) : (squareQ x).natAbs.size ≤ 2*(raw x).natAbs.size :=
  (Binary.mul_size _ _).trans (by omega)

theorem coeff_bits :
    (Tables.data p i g r m).coeffBits ≤
      4*((raw p.sigma).natAbs.size+(raw g).natAbs.size+(raw r).natAbs.size)+68 := by
  let b := squareQ p.sigma-squareQ r
  let k := squareQ g
  have x := square_bits p.sigma
  have y := square_bits r
  have z : k.natAbs.size ≤ 2*(raw g).natAbs.size := square_bits g
  have l : b.natAbs.size ≤ max (squareQ p.sigma).natAbs.size (squareQ r).natAbs.size+1 :=
    Int.size_natAbs_sub_le _ _
  have j := Int.size_natAbs_sub_le b k
  have t := sqrtQ_bits (b-k)
  have u := div_bits (-k) (sqrtQ (b-k))
  rw [Int.natAbs_neg] at u
  have a := Binary.mul_size k k
  have e := div_bits (FixedPoint.mul 64 k k) (b-k)
  have v := Int.size_natAbs_add_le k (FixedPoint.div 64 (FixedPoint.mul 64 k k) (b-k))
  apply Finset.sup_le
  intro n hn
  change n ∈ [b,k+FixedPoint.div 64 (FixedPoint.mul 64 k k) (b-k),
    FixedPoint.div 64 (-k) (sqrtQ (b-k)),sqrtQ (b-k)].toFinset at hn
  simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl <;> omega

end RationalTape
end ExpLUTSaved.Uniform
