import SigabaNeoStd.Lattices.GPU.Trapdoor.FastExp

/-! The 26-bit comparison prefix shared by the two rejection tests. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor

noncomputable section

abbrev ComparisonCoin := Fin (2^192)
abbrev PrefixBits := Fin (2^26)

/-- The leading comparison bits. A tie requires the remaining 166 bits. -/
def highBits (c : ComparisonCoin) : PrefixBits :=
  ⟨c.val / 2^166, (Nat.div_lt_iff_lt_mul (by positivity)).mpr c.isLt⟩

theorem highBits_bounds (c : ComparisonCoin) :
    ((highBits c).val:ℝ) / 2^26 ≤ c.val / 2^192 ∧
      (c.val:ℝ) / 2^192 < ((highBits c).val + 1 : ℝ) / 2^26 := by
  have hl : ((highBits c).val:ℝ) * 2^166 ≤ c.val := by
    exact_mod_cast Nat.div_mul_le_self c.val (2^166)
  have hu : (c.val : ℝ) < ((highBits c).val + 1:ℝ) * 2^166 := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^166)).mp
      (Nat.lt_succ_self (c.val / 2^166))
  constructor <;> linarith

/-- Output of the interval arithmetic before comparing a prefix. -/
structure FilterData where
  lo : ℝ
  hi : ℝ
  l : ℝ
  h : ℝ

/-- The three results in `gaussian.cuh`. A tie leaves the decision open. -/
def FilterData.test (d : FilterData) (b : ℕ) (p : PrefixBits) : Option Bool :=
  if b = 16 ∨ 64 ≤ d.lo then some false
  else if 64 ≤ d.hi then if p.val = 0 then none else some false
  else if d.h * 2^(26+b) ≤ (p.val:ℝ) then some false
  else if (p.val:ℝ) + 1 < d.l * 2^(26+b) then some true
  else none

end
end SigabaNeo.Lattices.GPU.Trapdoor
