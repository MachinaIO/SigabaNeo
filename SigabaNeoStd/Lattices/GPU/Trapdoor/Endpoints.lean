import SigabaNeoStd.Lattices.GPU.Trapdoor.Argument
import SigabaNeoStd.Lattices.GPU.Trapdoor.Interval

/-!
# Conversion of the two Q32.224 endpoints in perturb.cuh

The words at indices six and seven supply the leading 64 bits. The
upper conversion adds one unit before rounding. Only intervals with
a small upper endpoint need a bound on the rounding slack.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

namespace Decision

def loArg (n : ℕ) := Double.down (n / 2^192 : ℕ) / 2^32
def hiArg (n : ℕ) := Double.up (n / 2^192 + 1 : ℕ) / 2^32

def data (b : Bounds) : FilterData := Double.bounds (loArg b.lo) (hiArg b.hi)

theorem lo_nonneg (n : ℕ) : 0 ≤ loArg n :=
  div_nonneg (Double.Encloses.rounded (Nat.cast_nonneg _)).nonneg (by positivity)

private theorem top_le (n : ℕ) : ((n / 2^192 : ℕ) : ℝ) * 2^192 ≤ n := by
  exact_mod_cast Nat.div_mul_le_self n (2^192)

theorem lo_le (n : ℕ) : loArg n ≤ value n := by
  unfold loArg value
  linarith only [top_le n, Double.down_le (n / 2^192 : ℕ)]

theorem le_hi (n : ℕ) : value n ≤ hiArg n := by
  have he : (n:ℝ) < ((n / 2^192 + 1 : ℕ) : ℝ) * 2^192 := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^192)).mp
      (Nat.lt_succ_self (n / 2^192))
  unfold hiArg value
  linarith only [he, Double.le_up (n / 2^192 + 1 : ℕ)]

theorem hi_slack (n : ℕ) (hn : value n ≤ 17) : hiArg n ≤ value n + 1 := by
  have hu := (Double.up_bounds (Nat.cast_nonneg (n / 2^192 + 1))).2
  unfold hiArg value at *
  push_cast at hu ⊢
  linarith only [top_le n, hn, hu]

theorem steps (b : Bounds) (hl : value b.lo ≤ value b.hi) (hu : (data b).hi < 64) :
    FastExp (data b).lo (data b).hi (data b).l (data b).h :=
  Double.expBounds_run (lo_nonneg b.lo) ((lo_le b.lo).trans (hl.trans (le_hi b.hi))) hu.le

end Decision

end
end SigabaNeo.Lattices.GPU.Trapdoor
